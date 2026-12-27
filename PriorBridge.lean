import A128036

/-! How far do the odd-cover results go?
Each row is a vertex. In column j the letters 1 and 2 are the two sides
of the biclique, and 0 means the vertex is absent. Empty sides are allowed:
they do not help cover any edges. The bridge is fully proved. Two explicitly
stated literature inputs below are parameters, never new axioms.
-/
namespace Priority
open OddTernary
abbrev Row (n : Nat) := Fin n → Fin 3
abbrev Table (m n : Nat) := Fin m → Row n

def across (x y : Fin 3) : Bool := (x != 0) && (y != 0) && (x != y)
def incidence {n : Nat} (x : Row n) : Nat :=
  (List.finRange n).countP fun j => x j != 0
def crosses {n : Nat} (x y : Row n) : Nat :=
  (List.finRange n).countP fun j => across (x j) (y j)
def EdgeOdd {m n : Nat} (t : Table m n) : Prop :=
  ∀ a b, a ≠ b → crosses (t a) (t b) % 2 = 1
def VertexOdd {m n : Nat} (t : Table m n) : Prop :=
  ∀ a, incidence (t a) % 2 = 1

def Strong (m n : Nat) := ∃ t : Table m n, EdgeOdd t ∧ VertexOdd t

theorem parity {n : Nat} (x y : Row n) :
    hamming x y % 2 = (incidence x + incidence y + crosses x y) % 2 := by
  unfold hamming incidence crosses
  rw [← List.countP_eq_length_filter]
  generalize List.finRange n = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    have localId : ∀ a b : Fin 3,
        (if (a != b) = true then 1 else 0) % 2 =
        ((if (a != 0) = true then 1 else 0) + (if (b != 0) = true then 1 else 0) +
         (if across a b = true then 1 else 0)) % 2 := by decide +kernel
    simp only [List.countP_cons]
    have := localId (x j) (y j)
    omega

def shift {n : Nat} (u v : Row n) : Row n := fun j => v j - u j

theorem shift_dist {n : Nat} (u x y : Row n) :
    hamming (shift u x) (shift u y) = hamming x y := by
  have e : ∀ a b c : Fin 3, (b-a != c-a) = (b != c) := by decide +kernel
  simp only [hamming,shift,e]

theorem shift_weight {n : Nat} (u x : Row n) : incidence (shift u x) = hamming u x := by
  have e : ∀ a b : Fin 3, (b-a != 0) = (a != b) := by decide +kernel
  simp only [hamming,shift,incidence,List.countP_eq_length_filter,e]

theorem centre {m n : Nat} (h : Possible n (m+1)) : Strong m n := by
  obtain ⟨f,hf⟩ := h
  let t : Table m n := fun i => shift (f 0) (f i.succ)
  have hv : VertexOdd t := by
    intro i
    unfold t
    rw [shift_weight]
    exact hf _ _ (Ne.symm (Fin.succ_ne_zero i))
  refine ⟨t,?_,hv⟩
  intro i j ne
  have hh : hamming (t i) (t j) % 2 = 1 := by
    unfold t
    rw [shift_dist]
    exact hf _ _ (fun e => ne (Fin.succ_inj.mp e))
  rw [parity] at hh
  have hi := hv i
  have hj := hv j
  omega

theorem adjoin_zero {m n : Nat} (h : Strong m n) : Possible n (m+1) := by
  obtain ⟨t,he,hv⟩ := h
  let f : Table (m+1) n := Fin.cases (motive:=fun _ => Row n) (fun _ => 0) t
  have zero_left (i : Fin m) : hamming (f 0) (f i.succ) % 2 = 1 := by
    have e : ∀ b : Fin 3, (0 != b) = (b != 0) := by decide +kernel
    have hi := hv i
    simp only [incidence,List.countP_eq_length_filter] at hi
    simpa only [f,Fin.cases_zero,Fin.cases_succ,hamming,e] using hi
  refine ⟨f,?_⟩
  intro a b ne
  cases a using Fin.cases <;> cases b using Fin.cases
  · exact False.elim (ne rfl)
  · exact zero_left _
  · rw [← dist_ofFn,dist_symm,dist_ofFn]
    exact zero_left _
  · rename_i i j
    have hx := he i j (fun e => ne (congrArg Fin.succ e))
    have hi := hv i
    have hj := hv j
    simp only [f,Fin.cases_succ,parity]
    omega

theorem bridge (m n : Nat) : Possible n (m+1) ↔ Strong m n :=
  ⟨centre,adjoin_zero⟩

#print axioms bridge
end Priority

namespace Priority
open OddTernary

/-- Edge condition alone. At the perfect size, every column is necessary
    by the full binary rank of the adjacency matrix of K_(2n). -/
def Plain (m n : Nat) : Prop := ∃ t : Table m n, EdgeOdd t

/-- Theorem 4 of Huang, Yang and Chen (arXiv:2607.07448),
    phrased for tables with n slots. This is a proposition, not a proof. -/
def HYC : Prop := ∀ n : Nat, 1 ≤ n →
  (Plain (2*n) n ↔ (n%4 = 0 ∨ n%4 = 1) ∧ n ≠ 5)

/-- Theorem 17(iii) of Buchanan et al. (arXiv:2408.08598),
    phrased in the same table model. -/
def Buc : Prop := ∀ n : Nat, 1 ≤ n → ∀ t : Table (2*n) n, EdgeOdd t → VertexOdd t

theorem full_from_literature (a : HYC) (b : Buc) (n : Nat) (hn : 1 ≤ n) :
    Possible n (2*n+1) ↔ (n%4 = 0 ∨ n%4 = 1) ∧ n ≠ 5 := by
  rw [bridge, ← a n hn]
  constructor
  · rintro ⟨t,e,_⟩
    exact ⟨t,e⟩
  · rintro ⟨t,e⟩
    exact ⟨t,e,b n hn t e⟩

theorem pad {n m : Nat} (h : Possible n m) : Possible (n+1) m := by
  obtain ⟨C,⟨len,odd⟩,sz⟩ := indexed_to_list h
  apply list_to_indexed (C := C.map (List.cons (0:Fin 3)))
  · constructor
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      simp [len v hv]
    · rw [List.pairwise_map]
      apply odd.imp
      intro x y hxy
      simpa [dist] using hxy
  · simpa using sz

/-- Together with the recorded size at length 6 this gives all lower
    bounds in three residue classes. No lower bound from our proof is used. -/
theorem except_three (a : HYC) (b : Buc) (six : Possible 6 11)
    {n : Nat} (hn : 6 ≤ n) (hn3 : n%4 ≠ 3) : Possible n (bound n) := by
  unfold bound
  split
  · exact (full_from_literature a b n (by omega)).mpr (by omega)
  · by_cases h : n = 6
    · subst n
      exact six
    · have h' := pad ((full_from_literature a b (n-1) (by omega)).mpr (by omega))
      rw [show n-1+1=n by omega,show 2*(n-1)+1=2*n-1 by omega] at h'
      exact h'

/-- The precise additional question in the fourth residue class. -/
theorem remaining (k : Nat) :
    Possible (4*k+3) (8*k+5) ↔ Strong (8*k+4) (4*k+3) :=
  bridge (8*k+4) (4*k+3)

/-- Unconditional corollary of our own original construction.
    Kept separate from the comparison above. -/
theorem strong_all (k : Nat) (hk : 1 ≤ k) : Strong (8*k+4) (4*k+3) := by
  apply (remaining k).mp
  obtain ⟨_,hc,hs⟩ := lower (4*k+3) (by omega)
  apply list_to_indexed hc
  unfold bound at hs
  split at hs <;> omega

/-- The construction of Buchanan et al. (Theorems 7 and 11), oriented
    by index, with the extra vertex removed, for K_12. -/
def ordinary12 (a : Fin 12) (c : Fin 7) : Fin 3 :=
  if c.val = 6 then (if a.val < 6 then 1 else 2)
  else if c.val = a.val%6 then 1
  else if (if a.val < 6 then c.val < a.val%6 else a.val%6 < c.val) then 2 else 0

set_option maxHeartbeats 6000000 in
theorem ordinary12_check :
    EdgeOdd ordinary12 ∧ incidence (ordinary12 0) = 2 ∧ incidence (ordinary12 1) = 3 := by
  unfold EdgeOdd
  decide +kernel

theorem ordinary12_fails : ¬VertexOdd ordinary12 := by
  intro huv
  have h := huv 0
  rw [ordinary12_check.2.1] at h
  contradiction

#print axioms full_from_literature
#print axioms except_three
#print axioms remaining
#print axioms strong_all
#print axioms ordinary12_check
#print axioms ordinary12_fails
end Priority


namespace Priority
open OddTernary

/- The classical ternary [13,3,9] simplex code, evaluated on the 13
   projective points (1,i,j), (0,1,j), (0,0,1) of the projective plane.
   This illustrates why the numerical value at 13 is already implicit. -/
def simplex (a : Fin 27) (c : Fin 13) : Fin 3 :=
  let u := a.val / 9
  let v := a.val / 3 % 3
  let w := a.val % 3
  let e := if c.val < 9 then u + v * (c.val / 3) + w * (c.val % 3)
           else if c.val < 12 then v + w * (c.val % 3) else w
  ⟨e % 3, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 12000000 in
theorem simplex_distance : ∀ a b : Fin 27,
    a ≠ b → hamming (simplex a) (simplex b) = 9 := by
  decide +kernel

theorem classical13 : Possible 13 27 := by
  refine ⟨simplex, ?_⟩
  intro a b h
  rw [simplex_distance a b h]

#print axioms simplex_distance
#print axioms classical13
end Priority


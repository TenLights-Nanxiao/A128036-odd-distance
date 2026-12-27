import PriorBridge

/-!
# Perfect odd covers in the table notation
An independent proof of the part of Buchanan et al., arXiv:2408.08598,
Theorem 17(iii), used in this comparison. We also check that every column
of a perfect table has both sides nonempty. No mathlib or new axioms.

Over F₂ let F select the symmetric difference of rows, and G pair a
vector with each row using the symplectic form. EdgeOdd gives GF = I+J.
For an even number of rows I+J is an involution. At the perfect size F
is bijective. Evaluating F(I+J)G on a coordinate unit vector shows that
both sides have odd cardinality. Evaluating GF on all ones then proves
odd vertex incidence.
-/
namespace Perfect
open Priority
abbrev Bits (n : Nat) := Fin n → Bool
abbrev Two (n : Nat) := Bits n × Bits n

def bitSum : {n : Nat} → Bits n → Bool
  | 0, _ => false
  | _+1, x => x 0 ^^ bitSum (fun j => x j.succ)

theorem bit_count {n : Nat} (x : Bits n) :
    bitSum x = decide ((List.finRange n).countP x % 2 = 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bitSum,ih,List.finRange_succ,List.countP_cons,List.countP_map]
    simp only [Function.comp_def]
    cases e : x 0 <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

theorem bit_const {n : Nat} (a : Bool) :
    bitSum (n:=n) (fun _ => a) = (a && decide (n%2=1)) := by
  induction n with
  | zero => cases a <;> rfl
  | succ n ih => rw [bitSum,ih]; cases a <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

theorem bit_add {n : Nat} (f g : Bits n) :
    bitSum (fun i => f i ^^ g i) = (bitSum f ^^ bitSum g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitSum]
    rw [ih (fun j => f j.succ) (fun j => g j.succ)]
    simp only [Bool.xor_assoc,Bool.xor_left_comm]

theorem bit_scale {n : Nat} (c : Bool) (f : Bits n) :
    (c && bitSum f) = bitSum (fun i => c && f i) := by
  cases c <;> simp [bit_const]

theorem bit_swap {n m : Nat} (x : Fin n → Bits m) :
    bitSum (fun i => bitSum (x i)) = bitSum (fun j => bitSum (fun i => x i j)) := by
  induction n with
  | zero => simp only [bitSum,bit_const,Bool.false_and]
  | succ n ih =>
    simp only [bitSum]
    rw [ih (fun j => x j.succ),bit_add (x 0) (fun j => bitSum (fun i => x i.succ j))]

theorem bit_unit {n : Nat} (a : Fin n) (w : Bits n) :
    bitSum (fun j => decide (a = j) && w j) = w a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    cases a using Fin.cases
    · simp [bitSum,bit_const,Ne.symm (Fin.succ_ne_zero _)]
    · rename_i k
      simpa [bitSum,Fin.succ_ne_zero] using ih k (fun j => w j.succ)

def off {n : Nat} (x : Bits n) : Bits n := fun i => bitSum x ^^ x i

theorem involutive {n : Nat} (hn : n%2=0) (x : Bits n) :
    off (off x) = x := by
  funext i
  have e : bitSum (off x) = bitSum x := by
    unfold off
    rw [bit_add (fun _ => bitSum x) x,bit_const]
    simp [hn]
  rw [off,e,off]
  simp

def front {n : Nat} (b : Bool) (x : Bits n) : Bits (n+1) :=
  Fin.cases (motive := fun _ => Bool) b x

def enum : (n : Nat) → List (Bits n)
  | 0 => [fun _ => false]
  | n+1 => (enum n).map (front false) ++ (enum n).map (front true)

theorem in_enum {n : Nat} (x : Bits n) : x ∈ enum n := by
  induction n with
  | zero =>
    have e : x = (fun _ => false) := by funext i; exact Fin.elim0 i
    simp [enum,e]
  | succ n ih =>
    let y : Bits n := fun j => x j.succ
    have e : front (x 0) y = x := by
      funext i
      cases i using Fin.cases <;> simp [front,y]
    rw [enum,List.mem_append]
    cases h : x 0
    · exact Or.inl (List.mem_map.mpr ⟨y,ih y,h ▸ e⟩)
    · exact Or.inr (List.mem_map.mpr ⟨y,ih y,h ▸ e⟩)

theorem nmap {α β : Type} {l : List α} (h : l.Nodup) {f : α → β}
    (hf : Function.Injective f) : (l.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply h.imp
  intro a b ne eq
  exact ne (hf eq)

theorem enum_nodup (n : Nat) : (enum n).Nodup := by
  induction n with
  | zero => simp [enum]
  | succ n ih =>
    have h (b : Bool) : Function.Injective (front (n:=n) b) := by
      intro x y eq
      funext j
      simpa [front] using congrFun eq j.succ
    rw [enum,List.nodup_append]
    refine ⟨nmap ih (h false),nmap ih (h true),?_⟩
    intro u hu v hv eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
    have z := congrFun eq 0
    simp [front] at z

theorem finite_surj {n : Nat} {f : Bits n → Bits n}
    (h : Function.Injective f) : Function.Surjective f := by
  intro x
  obtain ⟨r,hr⟩ := OddTernary.Form.complete_list (nmap (enum_nodup n) h)
    (fun z _ => in_enum z)
  have l := hr.length_eq
  rw [List.length_append,List.length_map] at l
  have ez : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [ez,List.append_nil] at hr
  obtain ⟨y,_,e⟩ := List.mem_map.mp (hr.mem_iff.mpr (in_enum x))
  exact ⟨y,e⟩

def join {n : Nat} (x : Two n) : Bits (n+n) :=
  Fin.addCases (motive := fun _ => Bool) x.1 x.2
theorem join_inj {n : Nat} : Function.Injective (@join n) := by
  intro x y h
  apply Prod.ext
  · funext i
    simpa [join] using congrFun h (i.castAdd n)
  · funext i
    simpa only [join,Fin.addCases_right] using congrFun h (Fin.natAdd n i)

variable {m n : Nat}

def left (a : Fin 3) : Bool := decide (a=1)
def right (a : Fin 3) : Bool := decide (a=2)
def F (t : Table m n) (x : Bits m) : Two n :=
  (fun j => bitSum (fun i => x i && left (t i j)),
   fun j => bitSum (fun i => x i && right (t i j)))

def G (t : Table m n) (y : Two n) : Bits m := fun i =>
  bitSum (fun j => (left (t i j) && y.2 j) ^^ (right (t i j) && y.1 j))

theorem distributive (u v : Bits m) :
    (bitSum u ^^ bitSum v) = bitSum (fun i => u i ^^ v i) :=
  (bit_add u v).symm

theorem product (t : Table m n) (x : Bits m) (a : Fin m) :
    G t (F t x) a =
      bitSum (fun i => x i && bitSum (fun j => across (t a j) (t i j))) := by
  have h : ∀ u v : Fin 3, ∀ z : Bool,
      ((left u && (z && right v)) ^^ (right u && (z && left v))) =
        (z && across u v) := by decide +kernel
  unfold G F
  simp only [bit_scale,distributive,h]
  exact bit_swap (fun j i => x i && across (t a j) (t i j))

theorem GF (t : Table m n) (he : EdgeOdd t) (x : Bits m) :
    G t (F t x) = off x := by
  funext a
  have localEq (i : Fin m) :
      bitSum (fun j => across (t a j) (t i j)) = decide (a ≠ i) := by
    by_cases h : a = i
    · subst i
      simp [across,bit_const]
    · have q := he a i h
      unfold crosses at q
      rw [bit_count,q]
      simp [h]
  rw [product]
  have z (i : Fin m) : (x i && bitSum (fun j => across (t a j) (t i j))) =
      (x i ^^ (decide (a = i) && x i)) := by
    rw [localEq]
    by_cases h : a = i <;> simp [h]
  simp only [z]
  rw [bit_add x (fun i => decide (a = i) && x i),bit_unit]
  rfl

theorem FG (t : Table (n+n) n) (he : EdgeOdd t) (v : Two n) :
    F t (off (G t v)) = v := by
  have hn : (n+n)%2=0 := by omega
  have h : Function.Injective (fun x => join (F t x)) := by
    intro x y eq
    have a := congrArg (G t) (join_inj eq)
    rw [GF t he,GF t he] at a
    have b := congrArg off a
    rwa [involutive hn,involutive hn] at b
  obtain ⟨x,hx⟩ := finite_surj h (join v)
  have vx : F t x = v := join_inj hx
  rw [← vx,GF t he,involutive hn]

def unitR (j : Fin n) : Two n := (fun _ => false, fun i => decide (j = i))

theorem unitG (t : Table m n) (j : Fin n) :
    G t (unitR j) = fun i => left (t i j) := by
  funext a
  simpa only [G,unitR,Bool.and_false,Bool.xor_false,
    Bool.and_comm (left (t a _))] using bit_unit j (fun i => left (t a i))

theorem sides_odd (t : Table (n+n) n) (he : EdgeOdd t) (j : Fin n) :
    bitSum (fun i => left (t i j)) = true ∧
    bitSum (fun i => right (t i j)) = true := by
  have e := congrArg (fun y : Two n => y.2 j) (FG t he (unitR j))
  rw [unitG] at e
  let d := bitSum (fun i => left (t i j))
  have eq : ∀ (v : Fin 3) (b : Bool),
      ((b ^^ left v) && right v) = (b && right v) := by decide +kernel
  change bitSum (fun i => (d ^^ left (t i j)) && right (t i j)) = decide (j=j) at e
  simp [eq,← bit_scale] at e
  exact e

theorem sides_nonempty (t : Table (2*n) n) (he : EdgeOdd t) (j : Fin n) :
    (∃ i, t i j = 1) ∧ (∃ i, t i j = 2) := by
  revert t
  rw [Nat.two_mul]
  intro t he
  obtain ⟨h,k⟩ := sides_odd t he j
  constructor
  · apply Classical.byContradiction
    intro no
    have u (i : Fin (n+n)) : left (t i j) = false := by
      simp [left, show t i j ≠ 1 from fun e => no ⟨i,e⟩]
    simp [u,bit_const] at h
  · apply Classical.byContradiction
    intro no
    have u (i : Fin (n+n)) : right (t i j) = false := by
      simp [right, show t i j ≠ 2 from fun e => no ⟨i,e⟩]
    simp [u,bit_const] at k

theorem incidence_odd (t : Table (n+n) n) (he : EdgeOdd t) : VertexOdd t := by
  intro a
  let ones : Bits (n+n) := fun _ => true
  have e : F t ones = (fun _ => true,fun _ => true) := by
    apply Prod.ext
    · funext j
      simpa [F,ones] using (sides_odd t he j).1
    · funext j
      simpa [F,ones] using (sides_odd t he j).2
  have q := congrFun (GF t he ones) a
  rw [e] at q
  have localEq : ∀ x : Fin 3, (left x ^^ right x) = (x != 0) := by decide +kernel
  have en : (n+n)%2=0 := by omega
  simpa [G,off,ones,localEq,bit_const,en,bit_count,incidence] using q

theorem buchanan : Buc := by
  intro n _
  rw [Nat.two_mul]
  exact incidence_odd

/-- The precise unconditional bridge at the perfect size. -/
theorem perfect_iff (n : Nat) :
    OddTernary.Possible n (2*n+1) ↔ Plain (2*n) n := by
  rw [bridge,Nat.two_mul]
  constructor
  · rintro ⟨t,e,_⟩
    exact ⟨t,e⟩
  · rintro ⟨t,e⟩
    exact ⟨t,e,incidence_odd t e⟩

theorem full_if_HYC (a : HYC) (n : Nat) (hn : 1 ≤ n) :
    OddTernary.Possible n (2*n+1) ↔ (n%4=0 ∨ n%4=1) ∧ n ≠ 5 :=
  full_from_literature a buchanan n hn

#print axioms sides_odd
#print axioms sides_nonempty
#print axioms buchanan
#print axioms perfect_iff
#print axioms full_if_HYC
end Perfect


import PriorBridge

/-!
# What is needed in addition to published finite examples?
The examples below are checked as mathematical data, not taken on trust.
For n=6,7,8 see https://oeis.org/A128036 (revision 29, examples).
For n=9 see F. A. C. Cariboni, https://oeis.org/A128036/a128036.txt
For n=11,12 see F. J. Muñoz, https://oeis.org/A128036/a128036_1.txt
For n=13 use the classical simplex code checked in PriorBridge.lean.
This proof uses the general splice lemma from A128036.lean but none of
its lower-bound examples, its growth theorem, or its main theorem.
-/
namespace Historical
open OddTernary
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

/-- Read d₀ + 3 d₁ + … as d₀d₁… with exactly n positions. -/
def digits : Nat → Nat → Word
  | 0, _ => []
  | n+1, x => ⟨x % 3, Nat.mod_lt x (by decide)⟩ :: digits n (x/3)

def ex6 : Code := [0,351,702,576,192,310,590,206,431,539,161].map (digits 6)
def ex7 : Code := [0,1053,2106,1728,594,918,1269,1605,483,469,1600,1613,464].map (digits 7)
def ex8 : Code := [0,3159,6318,5184,1728,5277,1779,1765,2803,5272,5285,1760,5309,
  1853,3878,4850,1448].map (digits 8)

/-- Rows 4, 13, 15 (one-based) moved to the front. The rest keep their order. -/
def a := digits 9 15552
def b := digits 9 8170
def c := digits 9 14465
def other : Code := [0,9477,18954,5346,8370,11637,14349,4155,4249,11515,14560,
  8341,4352,8438,8231,11474].map (digits 9)
def ex9 : Code := a :: b :: c :: other

def ex11 : Code := [0,97686,16011,100557,133140,113250,38091,20784,74676,28041,
  135834,108901,14320,1315,170281,100444,48334,118138,10136,144218,154184].map (digits 11)
def ex12 : Code := [0,278694,240822,492096,327963,79212,361941,110679,28383,508056,
  109293,418582,438013,334522,438070,400399,56554,412684,445196,530690,271445,190562,
  299474,418652,140426].map (digits 12)

theorem val6  : Valid 6 ex6   := by unfold Valid; decide +kernel
theorem val7  : Valid 7 ex7   := by unfold Valid; decide +kernel
theorem val8  : Valid 8 ex8   := by unfold Valid; decide +kernel
theorem val9  : Valid 9 ex9   := by unfold Valid; decide +kernel
theorem val11 : Valid 11 ex11 := by unfold Valid; decide +kernel
theorem val12 : Valid 12 ex12 := by unfold Valid; decide +kernel

/-- Separate the two rows a=000001012 and b=121210201.
    The remaining 17 rows are re-labelled one coordinate at a time. -/
def relabel (x : Word) : Word :=
  List.zipWith (fun z uv => if z = uv.1 then 1 else if z = uv.2 then 2 else 0)
    x (a.zip b)
def core9 : Code := (c :: other).map relabel

theorem witnesses : dist a b = 9 ∧ relabel a = flat 1 ∧ relabel b = flat 2 := by
  decide +kernel

theorem patch_from_2019 : Block core9 := by
  unfold Block
  decide +kernel

/-- Normalize the first letter in an arbitrary nonempty family. -/
theorem seed_of_possible {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (h : Possible n m) : Seed n m := by
  obtain ⟨C,⟨hs,hp⟩,len⟩ := indexed_to_list h
  match C with
  | [] => simp at len; omega
  | [] :: _ => have hz := hs [] (by simp); simp at hz; omega
  | (x :: t) :: C =>
    let p := fun y : Letter => y - x
    have dist_p (u v : Word) : dist (u.map p) (v.map p) = dist u v := by
      induction u generalizing v with
      | nil => simp [dist]
      | cons i is ih =>
        cases v with
        | nil => simp [dist]
        | cons j js =>
          have e : ∀ i j k : Letter, (i-k = j-k) ↔ i=j := by decide +kernel
          simp only [List.map_cons, dist, ih, p, e]
    have hv : Valid n (((x::t)::C).map (List.map p)) := by
      constructor
      · intro z hz
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
        simpa using hs w hw
      · rw [List.pairwise_map]
        exact hp.imp (fun {u v} huv => by simpa only [dist_p] using huv)
    refine ⟨t.map p,C.map (List.map p),?_,by simpa using len⟩
    have e : p x = 0 := by
      have ee : ∀ y : Letter, y-y=0 := by decide +kernel
      exact ee x
    simpa only [List.map_cons,e] using hv

theorem lift {n m : Nat} (hn : 0 < n) (hm : 0 < m) (h : Possible n m) :
    Possible (n+8) (m+16) := by
  obtain ⟨t,C,hv,hl⟩ := seed_of_possible hn hm h
  apply list_to_indexed (splice patch_from_2019 hv)
  rw [List.length_append, List.length_map, List.length_map,
    show core9.length = 17 by rfl]
  omega

theorem basis (n : Nat) (hn : 6 ≤ n) (hu : n ≤ 13) :
    Possible n (bound n) := by
  have e : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact list_to_indexed val6 rfl
  · exact list_to_indexed val7 rfl
  · exact list_to_indexed val8 rfl
  · exact list_to_indexed val9 rfl
  · exact Priority.pad (list_to_indexed val9 rfl)
  · exact list_to_indexed val11 rfl
  · exact list_to_indexed val12 rfl
  · exact Priority.classical13

/-- Induction uses only the above basis and the splice with Cariboni's data. -/
theorem historicalLower (n : Nat) (hn : 6 ≤ n) : Possible n (bound n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 13
    · exact basis n hn h
    have hi := ih (n-8) (by omega) (by omega)
    have step := lift (by omega) (by unfold bound; split <;> omega) hi
    have s : bound (n-8)+16 = bound n := by
      unfold bound
      split <;> split <;> omega
    rwa [show n-8+8=n by omega,s] at step

/-- Re-obtain the optimum using the formalized upper bound. -/
theorem historicalMaximum (n : Nat) (hn : 6 ≤ n) :
    Possible n (bound n) ∧ ∀ m, Possible n m → m ≤ bound n :=
  ⟨historicalLower n hn,fun _ => maximal⟩

/-- Only the classical lengths 7, 9, 11 and the splice are needed here. -/
theorem fourthClass (k : Nat) (hk : 1 ≤ k) :
    Priority.Strong (8*k+4) (4*k+3) := by
  apply (Priority.remaining k).mp
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : k = 1
    · subst k
      exact list_to_indexed val7 rfl
    by_cases f : k = 2
    · subst k
      exact list_to_indexed val11 rfl
    have hi := ih (k-2) (by omega) (by omega)
    have step := lift (by omega) (by omega) hi
    rwa [show 4*(k-2)+3+8 = 4*k+3 by omega, show 8*(k-2)+5+16 = 8*k+5 by omega] at step

#print axioms witnesses
#print axioms patch_from_2019
#print axioms lift
#print axioms basis
#print axioms historicalLower
#print axioms historicalMaximum
#print axioms fourthClass
end Historical


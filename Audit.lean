import A128036
import Generate

/-!
Independent restatement.  Nothing from the proof file is opened.  In particular
this checks the meaning of "distance", the quantifiers, both exceptions,
and the bound without referring to any of its private helper definitions.
-/
namespace Audit

def capacity (n : Nat) : Nat :=
  if n = 3 then 4 else if n = 5 then 9 else
    if n % 4 = 0 ∨ n % 4 = 1 then 2*n+1 else 2*n-1

def fits (n m : Nat) : Prop :=
  ∃ w : Fin m → Fin n → Fin 3,
    (∀ i j, w i = w j → i = j) ∧
    ∀ i j, i ≠ j → ∃ k : Nat,
      (List.finRange n).countP (fun r => decide (w i r ≠ w j r)) = 2*k+1

theorem check (n m : Nat) : fits n m ↔ m ≤ capacity n := by
  have size : capacity n = OddTernary.exactSize n := by
    unfold capacity OddTernary.exactSize OddTernary.bound
    by_cases a : n = 3
    · subst n; rfl
    by_cases b : n = 5
    · subst n; rfl
    simp only [if_neg a,if_neg b]
    split <;> split <;> omega
  rw [size, ← OddTernary.classification]
  have count (u v : Fin n → Fin 3) :
      (List.finRange n).countP (fun r => decide (u r ≠ v r)) = OddTernary.hamming u v := by
    have d : ∀ a b : Fin 3, decide (a ≠ b) = (a != b) := by decide +kernel
    simp only [List.countP_eq_length_filter,OddTernary.hamming,d]
  constructor
  · rintro ⟨w,_,h⟩
    refine ⟨w, ?_⟩
    intro i j ne
    obtain ⟨k,hk⟩ := h i j ne
    rw [count] at hk
    omega
  · rintro ⟨w,h⟩
    refine ⟨w, OddTernary.family_injective w h, ?_⟩
    intro i j ne
    have := h i j ne
    refine ⟨OddTernary.hamming (w i) (w j) / 2, ?_⟩
    rw [count]
    omega

theorem question (n : Nat) (hn : 6 ≤ n) :
    ∃ w : Fin (if n % 4 = 0 ∨ n % 4 = 1 then 2*n+1 else 2*n-1) → Fin n → Fin 3,
      (∀ i j, w i = w j → i = j) ∧
      ∀ i j, i ≠ j → ∃ k : Nat,
        (List.finRange n).countP (fun r => decide (w i r ≠ w j r)) = 2*k+1 := by
  apply (check n _).2
  unfold capacity
  rw [if_neg (by omega : n ≠ 3), if_neg (by omega : n ≠ 5)]
  exact Nat.le_refl _

#print axioms OddTernary.optimal_output
#print axioms check
#print axioms question
end Audit

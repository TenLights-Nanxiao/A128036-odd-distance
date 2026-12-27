import Perfect
import Historical

/-!
# Two directions, with distinct proof dependencies

* "from_papers" and "three_classes" treat the published perfect-cover
  criterion as an explicit hypothesis. The code/cover correspondence and
  the perfect-table vertex parity have been proved without hypotheses.
* "recover_criterion" recovers that same published statement from our
  independent ternary-code proof. It is not an input to the first route.
* "historicalMaximum" in Historical.lean does not use either route.
-/
namespace Comparison
open OddTernary Priority

theorem pauli_perfect (n : Nat) :
    Pauli.Realizable n (2*n+1) ↔ Plain (2*n) n := by
  rw [← Perfect.perfect_iff]
  simp only [Pauli.Realizable, Possible, Pauli.anti_iff, Pauli.StringOp]

theorem from_papers (criterion : HYC) (n : Nat) (hn : 1 ≤ n) :
    Pauli.Realizable n (2*n+1) ↔ (n%4 = 0 ∨ n%4 = 1) ∧ n ≠ 5 :=
  (pauli_perfect n).trans (criterion n hn)

theorem three_classes (criterion : HYC) (n : Nat) (hn : 6 ≤ n)
    (h : n%4 ≠ 3) : Possible n (bound n) :=
  except_three criterion Perfect.buchanan (list_to_indexed Historical.val6 rfl) hn h

/-- This proves the criterion in the table model via our original solution. -/
theorem recover_criterion : HYC := by
  intro n hn
  rw [← Perfect.perfect_iff,classification]
  unfold exactSize bound
  split
  · omega
  split
  · omega
  split <;> omega

/-- Combined with the published upper bound, this shows precisely what
    the comparison with perfect covers leaves to prove for equality. -/
theorem reduction (criterion : HYC) :
    (∀ n, 6 ≤ n → Possible n (bound n)) ↔
    (∀ k, 1 ≤ k → Strong (8*k+4) (4*k+3)) := by
  constructor
  · intro h k hk
    apply (remaining k).mp
    have e : bound (4*k+3) = 8*k+5 := by unfold bound; split <;> omega
    rw [← e]
    exact h _ (by omega)
  · intro h n hn
    by_cases e : n%4 = 3
    · have h' := (remaining (n/4)).mpr (h _ (by omega))
      have b : bound n = 8*(n/4)+5 := by unfold bound; split <;> omega
      rwa [show 4*(n/4)+3=n by omega,← b] at h'
    · exact three_classes criterion n hn e

/-- An independently stated universal theorem using historical examples,
    with neither literature statement nor original lower bound as input. -/
theorem attained_with_old_data (n : Nat) (hn : 6 ≤ n) :
    ∃ f : Fin (if n%4 < 2 then 2*n+1 else 2*n-1) → Fin n → Fin 3,
      ∀ i j, i ≠ j →
        ((List.finRange n).filter fun k => f i k != f j k).length % 2 = 1 :=
  Historical.historicalLower n hn

#print axioms pauli_perfect
#print axioms from_papers
#print axioms three_classes
#print axioms recover_criterion
#print axioms reduction
#print axioms attained_with_old_data
end Comparison


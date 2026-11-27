import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace BoundedMatching

variable {Row Edge : Type*} [Fintype Row] [Fintype Edge]

def linearValue (a x : Edge → ℝ) : ℝ := ∑ e, a e * x e

private theorem linearValue_dual (A : Row → Edge → ℝ) (y : Row → ℝ) (x : Edge → ℝ) :
    linearValue (fun e => ∑ s, y s * A s e) x = ∑ s, y s * linearValue (A s) x := by
  simp only [linearValue]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- A witness taking unit value on a basis of tight rows also takes unit value on their span slice. -/
theorem tight_row_transfer (A : Row → Edge → ℝ) (y : Row → ℝ) (r x j : Edge → ℝ)
    (span : ∀ e, r e = ∑ s, y s * A s e)
    (tightX : ∀ s, linearValue (A s) x = 1)
    (tightJ : ∀ s, linearValue (A s) j = 1)
    (rowTight : linearValue r x = 1) : linearValue r j = 1 := by
  have hr : r = fun e => ∑ s, y s * A s e := funext span
  rw [hr, linearValue_dual] at rowTight ⊢
  simpa only [tightX, tightJ] using rowTight

theorem optimal_from_active_basis (A : Row → Edge → ℝ) (b y : Row → ℝ)
    (x : Edge → ℝ) (hnonneg : ∀ s, 0 ≤ y s) (hactive : ∀ s, linearValue (A s) x = b s) :
    ∀ z : Edge → ℝ, (∀ s, linearValue (A s) z ≤ b s) →
      linearValue (fun e => ∑ s, y s * A s e) z ≤
        linearValue (fun e => ∑ s, y s * A s e) x := by
  intro z hz
  rw [linearValue_dual, linearValue_dual]
  apply Finset.sum_le_sum
  intro s _
  rw [hactive s]
  exact mul_le_mul_of_nonneg_left (hz s) (hnonneg s)

theorem infeasible_from_certificate (A : Row → Edge → ℝ) (b y : Row → ℝ)
    (hnonneg : ∀ s, 0 ≤ y s) (hzero : ∀ e, ∑ s, y s * A s e = 0)
    (hneg : (∑ s, y s * b s) < 0) :
    ¬ ∃ x : Edge → ℝ, ∀ s, linearValue (A s) x ≤ b s := by
  rintro ⟨x, hx⟩
  have hle : (∑ s, y s * linearValue (A s) x) ≤ ∑ s, y s * b s :=
    Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hx s) (hnonneg s))
  rw [← linearValue_dual] at hle
  simp [linearValue, hzero] at hle
  linarith

/-- A bonus larger than the secondary objective on integral edge directions implements lexicography. -/
theorem positive_lex_bonus {k : ℤ} {r C : ℝ} (h : |r| < C) :
    0 < C * (k : ℝ) + r ↔ 0 < k ∨ (k = 0 ∧ 0 < r) := by
  have hc : 0 ≤ C := (abs_nonneg r).trans h.le
  have ⟨hlo, hhi⟩ := abs_lt.mp h
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hm := mul_le_mul_of_nonneg_left hk' hc
    have hneg : ¬0 < C * (k : ℝ) + r := by linarith
    simp [hneg, not_lt_of_ge hk.le, hk.ne]
  · subst k
    simp
  · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hm := mul_le_mul_of_nonneg_left hk' hc
    have hpos : 0 < C * (k : ℝ) + r := by linarith
    simp [hpos, hk]

/-- At most one extra clique vertex enforces the required parity on selected half-edges. -/
theorem parity_gadget (degree parity : Nat) (hp : parity ≤ 1) :
    ∃ dummy ≤ 1, ∀ selected ≤ degree,
      (degree + dummy - selected) % 2 = 0 ↔ selected % 2 = parity := by
  by_cases h : degree % 2 = parity
  · refine ⟨0, by decide, ?_⟩
    intro selected hselected
    omega
  · refine ⟨1, by decide, ?_⟩
    intro selected hselected
    omega

#print axioms optimal_from_active_basis
#print axioms tight_row_transfer
#print axioms infeasible_from_certificate
#print axioms positive_lex_bonus
#print axioms parity_gadget

end BoundedMatching

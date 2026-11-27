import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace CombinatorialPriceFlow

/-- Averaging the two difference bounds gives a valid utility at the signed price. -/
theorem market_price_average {left right negative positive demand : ℝ}
    (h₁ : demand ≤ left - negative) (h₂ : demand ≤ positive - right) :
    demand ≤ (left - right) / 2 + (positive - negative) / 2 := by
  linarith

/-- A feasible price and utility give both corresponding difference bounds. -/
theorem market_duplicate {price utility demand : ℝ} (h : demand ≤ price + utility) :
    demand ≤ price - (-utility) ∧ demand ≤ utility - (-price) := by
  constructor <;> linarith

/-- The floor error in a logarithmic demand and the floor error in a price
together change a comparison on a circuit by at most two. -/
theorem extremal_rounding {si sj ei ej pi pj : ℝ} (h : sj ≤ si)
    (ei0 : 0 ≤ ei) (ej1 : ej ≤ 1)
    (pi0 : 0 ≤ pi) (pi1 : pi ≤ 1) (pj0 : 0 ≤ pj) (pj1 : pj ≤ 1) :
    (sj + ej + pj) - (si + ei + pi) ≤ 2 ∧
    (sj + ej - pj) - (si + ei - pi) ≤ 2 := by
  constructor <;> linarith

/-- A visible negative-side witness excludes approximate positive-side feasibility. -/
theorem visible_dot_lower {n : ℕ} (i : Fin n) (y z : Fin n → ℝ) {eps : ℝ}
    (heps : 0 ≤ eps) (hy : ∀ j, -eps ≤ y j) (hyi : 1 / 4 - eps ≤ y i)
    (hz : ∀ j, 0 ≤ z j) (hzle : ∀ j, z j ≤ 1) (hzi : 1 / 4 ≤ z i) :
    1 / 16 - (n : ℝ) * eps ≤ ∑ j, z j * y j := by
  let f : Fin n → ℝ := fun j => z j * (y j + eps)
  have hf : ∀ j, 0 ≤ f j := fun j => mul_nonneg (hz j) (by linarith [hy j])
  have hi : 1 / 16 ≤ f i := by
    have hprod : (1 / 4 : ℝ) * (1 / 4) ≤ z i * (y i + eps) :=
      mul_le_mul hzi (by linarith) (by norm_num) (hz i)
    norm_num at hprod
    exact hprod
  have hsum : 1 / 16 ≤ ∑ j, f j :=
    hi.trans (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i))
  have hzsum : (∑ j, z j) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hzle j)
      _ = _ := by simp
  have hmul := mul_le_mul_of_nonneg_right hzsum heps
  simp only [f, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  linarith

/-- Each violated coordinate update decreases squared distance by more than `eps^2`. -/
theorem update_decreases {n : ℕ} (y witness dir : Fin n → ℝ) {eps : ℝ}
    (heps : 0 < eps) (hinner : eps < ∑ j, (y j - witness j) * dir j)
    (hnorm : (∑ j, dir j ^ 2) ≤ 1) :
    (∑ j, (y j - eps * dir j - witness j) ^ 2) <
      (∑ j, (y j - witness j) ^ 2) - eps ^ 2 := by
  have hexpand (j : Fin n) :
      (y j - eps * dir j - witness j) ^ 2 =
        (y j - witness j) ^ 2 - (2 * eps) * ((y j - witness j) * dir j) +
        eps ^ 2 * dir j ^ 2 := by ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hip := mul_lt_mul_of_pos_left hinner (show 0 < 2 * eps by linarith)
  have hsquare := mul_le_mul_of_nonneg_left hnorm (sq_nonneg eps)
  nlinarith

/-- Reciprocal coordinate scaling preserves the orthogonal pairing. -/
theorem reciprocal_dot {n : ℕ} (x y scale : Fin n → ℝ) (h : ∀ j, scale j ≠ 0) :
    (∑ j, (x j * scale j) * (y j / scale j)) = ∑ j, x j * y j := by
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, mul_div_cancel₀ (y j) (h j)]

#print axioms market_price_average
#print axioms market_duplicate
#print axioms extremal_rounding
#print axioms visible_dot_lower
#print axioms update_decreases
#print axioms reciprocal_dot

end CombinatorialPriceFlow

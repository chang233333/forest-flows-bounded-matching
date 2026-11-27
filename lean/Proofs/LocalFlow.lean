import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LocalCutFlow

private theorem single_row_step (a b : ℝ) (ha : 0 ≤ a) (active : a = 0 → 0 ≤ b) :
    ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → 0 ≤ a + s * b := by
  by_cases hb : 0 ≤ b
  · exact ⟨1, zero_lt_one, fun s hs _ => add_nonneg ha (mul_nonneg hs hb)⟩
  · have hn : 0 < -b := neg_pos.mpr (lt_of_not_ge hb)
    have hp : 0 < a := lt_of_le_of_ne ha (fun h => hb (active h.symm))
    refine ⟨a / (-b), div_pos hp hn, ?_⟩
    intro s _ hle
    have hs := (le_div_iff₀ hn).mp hle
    simpa only [mul_neg, neg_le_iff_add_nonneg] using hs

/-- A finite affine system needs only its active rows to determine feasible directions. -/
theorem common_step {Row : Type*} (rows : List Row) (a b : Row → ℝ)
    (feasible : ∀ i ∈ rows, 0 ≤ a i)
    (active : ∀ i ∈ rows, a i = 0 → 0 ≤ b i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ rows, ∀ s : ℝ, 0 ≤ s → s ≤ t → 0 ≤ a i + s * b i := by
  induction rows with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons i rest ih =>
    obtain ⟨t, ht, hstep⟩ := single_row_step (a i) (b i)
      (feasible i (List.mem_cons_self)) (active i (List.mem_cons_self))
    obtain ⟨u, hu, hsteps⟩ := ih
      (fun j hj => feasible j (List.mem_cons_of_mem _ hj))
      (fun j hj => active j (List.mem_cons_of_mem _ hj))
    refine ⟨min t u, lt_min ht hu, ?_⟩
    intro j hj s hs hle
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hstep s hs (hle.trans (min_le_left _ _))
    · exact hsteps j hj s hs (hle.trans (min_le_right _ _))

/-- A feasible displaced flow obeys the derivative bounds on saturated arcs. -/
theorem flow_bound_derivative {f x g d ε : ℝ} (hε : 0 < ε)
    (lower : 0 ≤ f + ε * g) (upper : f + ε * g ≤ x + ε * d) :
    (f = 0 → 0 ≤ g) ∧ (f = x → g ≤ d) := by
  constructor
  · intro h
    subst f
    exact nonneg_of_mul_nonneg_right (by simpa using lower) hε
  · intro h
    subst f
    have hle : ε * g ≤ ε * d := le_of_add_le_add_left upper
    by_contra! hlt
    exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left hlt hε)

/-- Once the limiting cut is identified, its unique root gives the maximal step. -/
theorem cut_root {a b lo hi : ℝ} (h : lo < hi)
    (good : 1 ≤ a + b * lo) (bad : a + b * hi < 1) :
    b < 0 ∧ (∀ r : ℝ, 1 ≤ a + b * r ↔ r ≤ (a - 1) / (-b)) := by
  have hb : b < 0 := by
    by_contra hn
    have hm := mul_le_mul_of_nonneg_left h.le (le_of_not_gt hn)
    linarith
  refine ⟨hb, fun r => ?_⟩
  rw [le_div_iff₀ (neg_pos.mpr hb), mul_neg, mul_comm r b]
  constructor <;> intro hr <;> linarith

/-- A packing term of weight at least `1/k` protects omitted cuts during the common step. -/
theorem heavy_join_step {k mass x z : ℝ} (hk : 1 ≤ k) (hmass : 1 / k ≤ mass)
    (hx : 1 + 2 * mass ≤ x) (hz : 0 ≤ z) :
    1 ≤ (1 - 2 / (k + 2)) * x + (2 / (k + 2)) * z := by
  have hkpos : 0 < k := by linarith
  have hden : 0 < k + 2 := by linarith
  have hmass' := (div_le_iff₀ hkpos).mp hmass
  have hθ : 0 ≤ 2 / (k + 2) := div_nonneg (by norm_num) hden.le
  have hθ' : 0 ≤ 1 - 2 / (k + 2) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hden).mpr
    linarith
  have hloss : (2 / (k + 2)) * (1 + 2 * mass) ≤ 2 * mass := by
    calc
      _ = (2 * (1 + 2 * mass)) / (k + 2) := by ring
      _ ≤ _ := (div_le_iff₀ hden).mpr (by nlinarith)
  calc
    1 ≤ (1 - 2 / (k + 2)) * (1 + 2 * mass) := by nlinarith
    _ ≤ (1 - 2 / (k + 2)) * x := mul_le_mul_of_nonneg_left hx hθ'
    _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hθ hz)

/-- Mixing towards a relaxation optimum contracts the gap at a feasible iterate. -/
theorem gap_step {θ x z v : ℝ} (hθ : 0 ≤ θ) (hrelax : z ≤ v) :
    (1 - θ) * x + θ * z - v ≤ (1 - θ) * (x - v) := by
  nlinarith [mul_le_mul_of_nonneg_left hrelax hθ]

#print axioms common_step
#print axioms flow_bound_derivative
#print axioms cut_root
#print axioms heavy_join_step
#print axioms gap_step

end LocalCutFlow

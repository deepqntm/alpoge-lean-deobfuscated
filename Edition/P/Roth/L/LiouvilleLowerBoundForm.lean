/- Reading edition
For an integer polynomial f of degree d >= 2 irreducible over Q with real root alpha and a
rational x/y within distance 1 of alpha, bounds the homogenized form value |F(x,y)| above by
y^d * d * L(f) * (L(f)+1)^d * |alpha - x/y|, where L is the coefficient L1 norm. Since F(x,y)
is a nonzero integer, this yields the Liouville-type lower bound |alpha - x/y| >= 1 / (d L(f)
(L(f)+1)^d y^d).
-/

import P.Roth.H.HomogenizationToDysonBound

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues MvPolynomial

theorem abs_evalBinaryPoly_homogenizeIntPoly_le {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    |((evalBinaryPoly (WeightedRothBounds.homogenizeIntPoly d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * |α - x / y|) := by
  have hfNeZero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : evalBinaryPoly (WeightedRothBounds.homogenizeIntPoly d f) x y ≠ 0 :=
      WeightedRothBounds.evalBinaryPoly_homogenizeIntPoly_ne_zero hfd hd hirr x y hy.ne'
  have hL1geOne : 1 ≤ univariateCoeffL1Norm f := by
    rw [← WeightedRothBounds.binaryPolyCoeffL1Norm_homogenizeIntPoly d f]
    apply WeightedRothBounds.one_le_binaryPolyCoeffL1Norm_of_ne_zero
    intro h
    apply hF0
    rw [h]
    simp [evalBinaryPoly]
  have hevalAlpha : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have halphaBound : |α| ≤ univariateCoeffL1Norm f := WeightedRothBounds.abs_root_le_univariateCoeffL1Norm hfd (by omega) hfNeZero hL1geOne hevalAlpha
  have hrR : |(x : ℝ) / y| ≤ univariateCoeffL1Norm f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := WeightedRothBounds.abs_eval_sub_eval_le_lipschitz hfd
      (by linarith : (1 : ℝ) ≤ univariateCoeffL1Norm f + 1) hrR (by linarith : |α| ≤ univariateCoeffL1Norm f
      + 1)
  rw [hevalAlpha, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have hHomEval := WeightedRothBounds.evalBinaryPoly_homogenizeIntPoly_eq_pow_mul_eval (K := ℝ) hfd.le x y hY.ne'
  rw [hHomEval, abs_mul, abs_pow, abs_of_pos hY]
  exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)

theorem liouville_lower_bound_abs_sub {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    1 / ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * (y : ℝ) ^ d) ≤ |α - x / y| := by
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : evalBinaryPoly (WeightedRothBounds.homogenizeIntPoly d f) x y ≠ 0 :=
      WeightedRothBounds.evalBinaryPoly_homogenizeIntPoly_ne_zero hfd hd hirr x y hy.ne'
  have hL1geOne : 1 ≤ univariateCoeffL1Norm f := by
    rw [← WeightedRothBounds.binaryPolyCoeffL1Norm_homogenizeIntPoly d f]
    apply WeightedRothBounds.one_le_binaryPolyCoeffL1Norm_of_ne_zero
    intro h
    apply hF0
    rw [h]
    simp [evalBinaryPoly]
  have hdPos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdenomPos : 0 < (d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * (y : ℝ) ^ d := by
    have : (0 : ℝ) < univariateCoeffL1Norm f + 1 := by linarith
    have : (0 : ℝ) < univariateCoeffL1Norm f := by linarith
    positivity
  have hformGeOne : (1 : ℝ) ≤ |((evalBinaryPoly (WeightedRothBounds.homogenizeIntPoly d f) x y : ℤ) : ℝ)| := by
    have := Int.one_le_abs hF0
    rw [← Int.cast_abs]
    exact_mod_cast this
  rw [div_le_iff₀ hdenomPos]
  calc (1 : ℝ) ≤ |((evalBinaryPoly (WeightedRothBounds.homogenizeIntPoly d f) x y : ℤ) : ℝ)| := hformGeOne
    _ ≤ (y : ℝ) ^ d * (d * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * |α - x / y|) :=
        abs_evalBinaryPoly_homogenizeIntPoly_le hfd hd hirr hα hy h1
    _ = |α - x / y| * ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * (y : ℝ) ^ d) := by ring

end ArithBounds.RothTheorem2

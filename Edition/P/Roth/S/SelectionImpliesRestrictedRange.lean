/- Reading edition
Proves that the prime selection bound implies the restricted range bound, by contradiction. Put
H = min(x, y) and logH = log H. Bound the log heights of x, y and F(x, y) by multiples of logH,
and normalise them by J = 4(d+2) logH into weights tau. Apply the selection hypothesis to the
graph point, using the Roth coordinate monomials and vanishing thresholds. This gives a prime
and an auxiliary polynomial that vanishes on the graph point, which contradicts the assumed
nonvanishing.
-/

import P.Roth.R.RothTheoremGraphPolynomialBounds
import P.Roth.R.RothThresholdArithmetic
import P.Roth.W.WeightedRothLiouvilleBound

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial Liouville

theorem selectionImpliesRestrictedRangeBound_holds : SelectionImpliesRestrictedRangeBound := by
  intro n d k K h e t₀ J₀ Q κ _ hG hN hC F hF hFNontrivial x y hx hy hxy hxH hyLeScaledX hm hT
  by_contra hcon
  push_neg at hcon
  have hG' := hG
  obtain ⟨_, hh, hKeAtLeastFour, _, _, hhk, hKeLeIndex, hdk, hκ, _, _⟩ := hG'
  have hOneLeIndex : 1 ≤ k := by omega
  have hdLeIndex : d ≤ k := by omega
  have hFourDLeIndexReal : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hIndexPos : (0 : ℝ) < k := by linarith
  have hKeLeIndexReal : ((K : ℝ) + e) ≤ k := by exact_mod_cast hKeLeIndex
  have hKeAtLeastFourReal : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hKeAtLeastFour
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hFNontrivial (by simp [evalBinaryPoly])
  have hOneLeCoeffNorm : 1 ≤ binaryPolyCoeffL1Norm F := WeightedRothBounds.one_le_binaryPolyCoeffL1Norm_of_ne_zero hF0
  have hLogHeightNonneg : 0 ≤ Real.log (binaryPolyCoeffL1Norm F) := Real.log_nonneg hOneLeCoeffNorm
  obtain ⟨H, hHDef⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← hHDef] at hT hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hHLeX : H ≤ x := hHDef ▸ min_le_left _ _
  have hHLeY : H ≤ y := hHDef ▸ min_le_right _ _
  have hOneLeH : 1 ≤ H := hHDef ▸ le_min hx1 hy1
  have hHPos : 0 < H := by linarith
  have hxLeScaledH : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [hHDef, h2]
      nlinarith
    · rw [hHDef, h2]
      exact h1
  have hyLeScaledH : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast hyLeScaledX
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [hHDef, h2]
      exact h1
    · rw [hHDef, h2]
      nlinarith
  obtain ⟨logH, hLogHDef⟩ : ∃ logH : ℝ, logH = Real.log H := ⟨_, rfl⟩
  rw [← hLogHDef] at hT hcon
  unfold logHeightThresholdConstant at hT
  push_cast at hT
  have hA1 : (1 : ℝ) ≤ 1 + Real.log (binaryPolyCoeffL1Norm F) := by linarith
  have hSqLeWeighted : ((k : ℝ) + 1) ^ 2 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (J₀ : ℝ) + Q + 1 := by
      have h1 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      linarith
    exact le_mul_of_one_le_left (sq_nonneg _) this
  have hWeightLeWeighted : (J₀ : ℝ) + Q + 1 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_right (by positivity) this
  have hCNonneg : (0 : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by positivity
  have hCA : ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 ≤ logH := by
    have := mul_le_mul_of_nonneg_left hA1 hCNonneg
    linarith
  have hJ₀ : (J₀ : ℝ) ≤ logH := by
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hQl : (Q : ℝ) * Real.log (binaryPolyCoeffL1Norm F) ≤ logH := by
    have h1 : (Q : ℝ) * Real.log (binaryPolyCoeffL1Norm F) ≤ ((J₀ : ℝ) + Q + 1) * (1 + Real.log (binaryPolyCoeffL1Norm F)) := by
      have h0 : (0 : ℝ) ≤ ((J₀ : ℝ) + 1) * (1 + Real.log (binaryPolyCoeffL1Norm F)) :=
        mul_nonneg (by positivity) (by linarith)
      have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have e : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (binaryPolyCoeffL1Norm F)) =
          Q * Real.log (binaryPolyCoeffL1Norm F) + (((J₀ : ℝ) + 1) * (1 + Real.log (binaryPolyCoeffL1Norm F)) + Q) := by ring
      rw [e]
      linarith
    have h2 : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (binaryPolyCoeffL1Norm F)) ≤
        ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 * (1 + Real.log (binaryPolyCoeffL1Norm F)) :=
      mul_le_mul_of_nonneg_right hWeightLeWeighted (by linarith)
    linarith
  have hIndexNormLeLogH : (k : ℝ) * (1 + Real.log (binaryPolyCoeffL1Norm F)) ≤ logH := by
    have h1 : (k : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log (binaryPolyCoeffL1Norm F))
    linarith
  have hIndexSqLeLogH : (k : ℝ) * k ≤ logH := by linarith
  have hOneLeLogH : 1 ≤ logH := by
    have : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hLogHPos : 0 < logH := by linarith
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * logH := le_mul_of_one_le_right (by linarith) hOneLeLogH
  have hdLogHNonneg : 0 ≤ (d : ℝ) * logH := mul_nonneg hdNonneg hLogHPos.le
  have hKappaLogHNonneg : 0 ≤ κ * logH := mul_nonneg hκ hLogHPos.le
  have hLogDPlusTwoLe : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hLogHeightUpper : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → integerLogHeight v ≤ Real.log ((d : ℝ) + 2) +
      logH := by
    intro v hv1 hvLeScaledH
    have hvPos : (0 : ℝ) < v := by linarith
    have hvNe : v ≠ 0 := by exact_mod_cast hvPos.ne'
    have hdPlusTwoNe : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [WeightedRothBounds.Liouville.integerLogHeight_eq_log_abs_of_ne_zero hvNe, abs_of_pos hvPos, hLogHDef, ← Real.log_mul hdPlusTwoNe
        hHPos.ne']
    exact Real.log_le_log hvPos hvLeScaledH
  have hLogHeightLower : ∀ v : ℤ, H ≤ (v : ℝ) → logH ≤ integerLogHeight v := by
    intro v hHLeV
    have hvPos : (0 : ℝ) < v := by linarith
    have hvNe : v ≠ 0 := by exact_mod_cast hvPos.ne'
    rw [WeightedRothBounds.Liouville.integerLogHeight_eq_log_abs_of_ne_zero hvNe, abs_of_pos hvPos, hLogHDef]
    exact Real.log_le_log hHPos hHLeV
  have hLogHtXUpper := hLogHeightUpper x hx1 hxLeScaledH
  have hLogHtYUpper := hLogHeightUpper y hy1 hyLeScaledH
  have hLogHtXLower := hLogHeightLower x hHLeX
  have hLogHtYLower := hLogHeightLower y hHLeY
  have hKeLogLe : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ logH := by
    have h1 : Real.log ((d : ℝ) + 2) ≤ k := by linarith
    have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h3 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ k * Real.log ((d : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hKeLeIndexReal h2
    have h4 : (k : ℝ) * Real.log ((d : ℝ) + 2) ≤ k * k := mul_le_mul_of_nonneg_left h1 hIndexPos.le
    linarith
  have hlm : integerLogHeight (evalBinaryPoly F x y) = Real.log |(evalBinaryPoly F x y : ℝ)| :=
      WeightedRothBounds.Liouville.integerLogHeight_eq_log_abs_of_ne_zero hm
  have hLogHtEvalNonneg : 0 ≤ integerLogHeight (evalBinaryPoly F x y) := Real.log_nonneg (le_max_left _ _)
  rw [← hlm] at hcon
  obtain ⟨J, hJDef⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * logH := ⟨_, rfl⟩
  have hJPos : 0 < J := by
    rw [hJDef]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this hLogHPos
  have hJQuarter : J / 4 = ((d : ℝ) + 2) * logH := by rw [hJDef]; ring
  have hLogHLeJ : logH ≤ J := by rw [hJDef]; linarith
  obtain ⟨lam, hLamDef⟩ : ∃ lam : ℝ, lam = logH / J := ⟨_, rfl⟩
  obtain ⟨s, hSDef⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hSDef]; positivity
  have hLamNonneg : 0 ≤ lam := by
    rw [hLamDef]
    exact div_nonneg hLogHPos.le hJPos.le
  obtain ⟨τ, hTauDef⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => integerLogHeight (graphPoint F x y l) / J := ⟨_, rfl⟩
  have hTauMulJ : ∀ l, τ l * J = integerLogHeight (graphPoint F x y l) := fun l => by rw [hTauDef, div_mul_cancel₀ _ hJPos.ne']
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l => by
    rw [hTauDef]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hJPos.le
  have hGraphPtZero : graphPoint F x y 0 = x := rfl
  have hGraphPtOne : graphPoint F x y 1 = y := rfl
  have hz2 : graphPoint F x y 2 = evalBinaryPoly F x y := rfl
  have hzJ : ∀ l, integerLogHeight (graphPoint F x y l) ≤ J / 4 := by
    intro l
    rw [hJQuarter]
    fin_cases l
    · show integerLogHeight x ≤ _
      linarith
    · show integerLogHeight y ≤ _
      linarith
    · show integerLogHeight (evalBinaryPoly F x y) ≤ _
      linarith
  have hScaleDiv : ∀ a c : ℝ, a ≤ c * logH → a / J ≤ c * lam := fun a c h => by
    rw [hLamDef, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hJPos.le
  have hLogDPlusTwoLeS : Real.log ((d : ℝ) + 2) ≤ s * logH := by
    rw [hSDef, one_div, inv_mul_eq_div, le_div_iff₀ (show (0 : ℝ) < (K : ℝ) + e by linarith)]
    linarith
  obtain ⟨D, hD0, hDenomBound, hNonvanishing⟩ := hN F hF hFNontrivial
  have hProdNe : x * y * D ≠ 0 := mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hD0
  have hLogHtProdLe : integerLogHeight (x * y * D) ≤ k * J := by
    have h1 := WeightedRothBounds.Liouville.integerLogHeight_mul_le_add (x * y) D
    have h2 := WeightedRothBounds.Liouville.integerLogHeight_mul_le_add x y
    have hOneLeIndexReal : (1 : ℝ) ≤ k := by exact_mod_cast hOneLeIndex
    have h3 : J ≤ (k : ℝ) * J := le_mul_of_one_le_left hJPos.le hOneLeIndexReal
    linarith
  have hTauEq : ∀ l, τ l = integerLogHeight (graphPoint F x y l) / J := fun l => by rw [hTauDef]
  obtain ⟨p, hp, hPrimeLe, hkp, hVanishOnGraph⟩ := hC J (graphPoint F x y) (graphRelationPoly F) rothCoordinateMonomials (rothMonomialExponents K (3 * h)) τ
    (rothVanishingThresholds (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))) (x * y * D)
    (by linarith)
    (fun l => ⟨(hTauMulJ l).ge, le_of_mul_le_mul_right (by rw [hTauMulJ l]; linarith [hzJ l]) hJPos⟩)
    (fun i => ⟨graphRelationPoly_polynomialBound_of_isHomogeneous hF.1 hdLeIndex hOneLeIndex hOneLeCoeffNorm (hQl.trans hLogHLeJ) i, eval_graphPoint_graphRelationPoly_eq_zero F x y
        i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · obtain ⟨hFirstThreshold, hFirstWeightedSum⟩ := rothFirstThreshold_bounds hG hLogHPos hLogHtYLower hJDef hLamDef hSDef
        refine ⟨fun f => ⟨rothCoordinateMonomials_polynomialBound hOneLeIndex hJPos.le 0 f, ?_, ?_, ?_⟩, ?_, hFirstThreshold, ?_⟩
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · rw [eval_graphPoint_rothCoordinateMonomials_zero]
          fin_cases f
          · exact hy
          · exact one_pos
        · rw [eval_graphPoint_rothCoordinateMonomials_zero]
          fin_cases f
          · exact hzJ 1
          · show integerLogHeight 1 ≤ J / 4
            rw [WeightedRothBounds.Liouville.integerLogHeight_eq_zero_of_abs_le_one (by norm_num)]
            positivity
        · intro f f' hff
          rw [eval_graphPoint_rothCoordinateMonomials_zero, eval_graphPoint_rothCoordinateMonomials_zero]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact isCoprime_one_right |
              exact isCoprime_one_left
        · rw [Fin.sum_univ_two, eval_graphPoint_rothCoordinateMonomials_zero, eval_graphPoint_rothCoordinateMonomials_zero]
          show _ ≤ ((K : ℕ) : ℝ) * (integerLogHeight y / J) + ((0 : ℕ) : ℝ) * (integerLogHeight 1 / J)
          rw [Nat.cast_zero, zero_mul, add_zero]
          exact hFirstWeightedSum
      · obtain ⟨hSecondThreshold, hSecondWeightedSum⟩ := rothSecondThreshold_bounds hG hLogHPos hLogHtXLower hLogHtYLower hJDef hLamDef hSDef
        refine ⟨fun f => ⟨rothCoordinateMonomials_polynomialBound hOneLeIndex hJPos.le (0 + 1) f, ?_, ?_, ?_⟩, ?_, hSecondThreshold, ?_⟩
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · rw [eval_graphPoint_rothCoordinateMonomials_succ]
          fin_cases f
          · exact hx
          · exact hy
        · rw [eval_graphPoint_rothCoordinateMonomials_succ]
          fin_cases f
          · exact hzJ 0
          · exact hzJ 1
        · intro f f' hff
          rw [eval_graphPoint_rothCoordinateMonomials_succ, eval_graphPoint_rothCoordinateMonomials_succ]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact hxy | exact hxy.symm
        · rw [Fin.sum_univ_two, eval_graphPoint_rothCoordinateMonomials_succ, eval_graphPoint_rothCoordinateMonomials_succ]
          exact hSecondWeightedSum
      · omega)
    hProdNe hLogHtProdLe
  have hTauZeroLe : τ 0 ≤ (1 + s) * lam := by
    rw [hTauEq 0]
    exact hScaleDiv _ _ (by rw [hGraphPtZero]; linarith)
  have hTauOneLe : τ 1 ≤ (1 + s) * lam := by
    rw [hTauEq 1]
    exact hScaleDiv _ _ (by rw [hGraphPtOne]; linarith)
  have hTauTwoLe : τ 2 ≤ ((d : ℝ) * (1 + s) - κ) * lam := by
    rw [hTauEq 2]
    refine hScaleDiv _ _ ?_
    rw [hz2]
    have := mul_nonneg (mul_nonneg hdNonneg hs0) hLogHPos.le
    linarith
  obtain ⟨P, hP, hPNotVanish⟩ := hNonvanishing x y hx hy hxy hm p hp hkp hPrimeLe lam s τ hLamNonneg hs0 (hTauNonneg 0) hTauZeroLe (hTauNonneg 1)
      hTauOneLe (hTauNonneg 2) hTauTwoLe
  exact hPNotVanish (hVanishOnGraph P hP)

end ArithBounds.RothTheorem2

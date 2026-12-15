/- Reading edition
Sets up Witt-vector linear forms alpha X0 + beta X1, evaluations of integer binary forms, and
vanishing-weight ideals over F_p-bar coordinate polynomial rings, then states as Props the
ingredients of the effective Roth argument: good reduction with a discriminant bound, Hensel
factorization into linear forms, Siegel-type auxiliary polynomial existence (Chernoff and
exponential criteria), product vanishing transfer, derivative lowering of vanishing,
Bezout-type monomial identities, graph relation reduction, and nonvanishing at graph points. It
proves that these ingredients together with a parameter-existence statement imply
RothParametersExistWith for the polynomial Roth index bound, under both the Chernoff and
exponential admissibility conditions.
-/

import P.Roth.R.RothParameterStatements
import P.Roth.P.PolynomialTowerParameters

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

abbrev constantBinaryDegreeVector (n : ℕ) : Fin 2 → ℕ := fun _ => n

def wittLinearForm (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n)) :=
  WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n))) α * wittVariables p (constantBinaryDegreeVector n)
      (PrimeCoordinates.PrimeFieldClosure p) 0 +
    WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n))) β * wittVariables p (constantBinaryDegreeVector n)
        (PrimeCoordinates.PrimeFieldClosure p) 1

def wittEvalBinaryForm (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) : WittVector p
    (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n)) :=
  aeval (wittVariables p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p)) F

def vanishingWeightIdeal {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (dep : ι → ℕ) (n : ℕ)
    (f : WittVector p (CoordPolynomial K dep)) (t : ℝ) : Ideal (CoordPolynomial K dep) :=
  Ideal.span
      ((weightAtLeast p (fun _ : Unit => n) K 1 t).map
      (ev K (fun _ : Unit => n) (fun _ => f)).toLinearMap : Set (CoordPolynomial K dep))

def renamePairToTripleCoords (p : ℕ) [Fact p.Prime] (n : ℕ) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (constantBinaryDegreeVector n) →ₐ[PrimeCoordinates.PrimeFieldClosure p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin 3 => n) :=
  rename fun v => (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : CoordIndex (fun _ : Fin 3 => n))

def wittGraphRelationFamily (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    CoordinateFamily p Unit (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n) :=
  fun j => aeval (wittVariables p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p)) (graphRelationPoly F j)

def GoodReductionDiscriminantBound : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → SquarefreeHomogeneousForm d F → evalBinaryPoly F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ ArithmeticCore.integerLogHeight D ≤ (2 * d) ^ 3 * (1 + Real.log (binaryPolyCoeffL1Norm F)) ∧ ∀ (p : ℕ) [Fact p.Prime], ¬
        (p : ℤ) ∣ D →
      ¬ (p : ℤ) ∣ evalBinaryPoly F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) F)

def WittLinearFactorizationExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ evalBinaryPoly F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) F) →
    ∃ α β : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p),
        (∀ j < n, (wittEvalBinaryForm p n F).coeff j = (∏ i, wittLinearForm p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j →
          (α i * β j - α j * β i).coeff 0 ≠ 0

def AuxiliaryPolynomialExists (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n), Q ≠ 0 ∧ Q ∈ exactWeight p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) 1 e ∧
      ∀ i, Q ∈ vanishingWeightIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n) n (wittLinearForm p n (α i) (β i)) ν

def AuxiliaryPolynomialChernoffCriterion : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomialUpperTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
        AuxiliaryPolynomialExists n d e ν

def AuxiliaryPolynomialExponentialCriterion : Prop :=
  ∀ (n d e ν : ℕ) (lam : ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n) →
        AuxiliaryPolynomialExists n d e ν

def ProductVanishingTransfer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n)) (E : ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
        (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ exactWeight p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) 1 E →
    (∀ i, Q ∈ vanishingWeightIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n) n (wittLinearForm p n (α i) (β i)) t) →
    transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      vanishingWeightIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n) n (∏ i, wittLinearForm p n (α i) (β i)) t

def DerivativeLowersVanishingWeight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeCoordinates.PrimeFieldClosure p))
      (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n))
    (ν c : ℝ) (I : WittMultiIndex (constantBinaryDegreeVector n)), Q ∈ vanishingWeightIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n) n (wittLinearForm p n α β) ν →
        indexWeight p 1 I ≤ c →
    D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈ vanishingWeightIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n) n (wittLinearForm p n α β) (ν - c)

def DerivativeIdealContainsBinaryForm : Prop :=
  ∀ (n N₁ : ℕ) (p : ℕ) [Fact p.Prime], 1 ≤ n → polynomialCertificateDegreeBound (2 * (n - 1)) N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] (Q : CoordPolynomial K (constantBinaryDegreeVector n)) (γ : ℝ), Q ≠ 0 →
        Q ∈ exactWeight p (constantBinaryDegreeVector n) K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ polynomialCertificateDegreeBound (2 * (n - 1)) N₁ ∧ transferMap p (constantBinaryDegreeVector n) K h ∈ derivativeIdeal p (4 * n - 1) Q

def MonomialBezoutIdentities : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))

def GraphRelationReductionLemma : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t : ℕ) (F : MvPolynomial (Fin 2) ℤ)
      (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n))
    (E κ lam s : ℝ) (τ : Fin 3 → ℝ), 1 ≤ n → F.IsHomogeneous d → A ∈ exactWeight p (constantBinaryDegreeVector n)
        (PrimeCoordinates.PrimeFieldClosure p) 1 E →
    E ≤ k → A ∈ vanishingWeightIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n) n (wittEvalBinaryForm p n F) t → 0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤
        (d * (1 + s) - κ) * lam →
    ∃ P ∈ weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k ⊓
        weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) τ (lam * ((1 + s) * E - κ * ((t : ℝ) - 1))),
      renamePairToTripleCoords p n A - P ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittGraphRelationFamily p n F) * weightAtMost p
          (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 E

def MonomialPowerEvalNonvanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬
      (p : ℤ) ∣ x * y →
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin 3 => n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (graphPoint F x y))
      (transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H)) ≠ 0

def BinomialTailScalingBound : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 → binomialUpperTail n (c * s) ≤ c
      * binomialUpperTail n s

def AuxiliaryParameterConditions (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * n ≤ ν + 1 ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧
    polynomialCertificateDegreeBound (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k

def ChernoffRothParametersExist : Prop :=
  BinomialTailScalingBound → ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ThueSiegelAdmissible n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ, RothParameterConditions n d (polynomialRothIndexBound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
        AuxiliaryParameterConditions n d (polynomialRothIndexBound n d t) K h e t₀ ν ∧
      0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomialUpperTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def ExponentialRothParametersExist : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ThueSiegelAdmissibleChernoff n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ), RothParameterConditions n d (polynomialRothIndexBound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      AuxiliaryParameterConditions n d (polynomialRothIndexBound n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def AuxiliaryNonvanishingImplication : Prop :=
  GoodReductionDiscriminantBound → WittLinearFactorizationExists → ProductVanishingTransfer → DerivativeLowersVanishingWeight →
      DerivativeIdealContainsBinaryForm → MonomialBezoutIdentities → GraphRelationReductionLemma → MonomialPowerEvalNonvanishing →
    ∀ (n d k K h e t₀ ν : ℕ) (κ : ℝ), 3 ≤ d → 0 ≤ κ → AuxiliaryParameterConditions n d k K h e t₀ ν →
        AuxiliaryPolynomialExists n d e ν →
      RothNonvanishingHypothesis n d k K h e t₀ κ

theorem rothParametersExist_of_chernoff (hC : BinomialTailScalingBound) (hP : ChernoffRothParametersExist) (h5 :
    AuxiliaryPolynomialChernoffCriterion)
    (hA : AuxiliaryNonvanishingImplication) (h1 : GoodReductionDiscriminantBound)
    (h2 : WittLinearFactorizationExists) (h4 : ProductVanishingTransfer) (hDeriv : DerivativeLowersVanishingWeight)
        (h7 : DerivativeIdealContainsBinaryForm) (hBezout : MonomialBezoutIdentities) (hRelation : GraphRelationReductionLemma)
    (hNonvanish : MonomialPowerEvalNonvanishing) : RothParametersExistWith polynomialRothIndexBound ThueSiegelAdmissible := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 hDeriv h7 hBezout hRelation hNonvanish n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν hA'.1 he hν hc)⟩

theorem rothParametersExist_of_exponential (hP : ExponentialRothParametersExist) (h5 :
    AuxiliaryPolynomialExponentialCriterion)
    (hA : AuxiliaryNonvanishingImplication) (h1 : GoodReductionDiscriminantBound) (h2 : WittLinearFactorizationExists)
    (h4 : ProductVanishingTransfer) (hDeriv : DerivativeLowersVanishingWeight) (h7 : DerivativeIdealContainsBinaryForm)
        (hBezout : MonomialBezoutIdentities) (hRelation : GraphRelationReductionLemma) (hNonvanish : MonomialPowerEvalNonvanishing) :
    RothParametersExistWith polynomialRothIndexBound ThueSiegelAdmissibleChernoff := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 hDeriv h7 hBezout hRelation hNonvanish n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν lam hA'.1 he hl hc)⟩

end ArithBounds.RothTheorem2

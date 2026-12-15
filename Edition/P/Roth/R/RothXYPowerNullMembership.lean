/- Reading edition
Weight bookkeeping lemmas for the transfer map from two-variable polynomials into Witt
coordinate polynomials, including how weights behave under the embedding of pair coordinates
into triple coordinates. The main theorem uses a monomial Bezout identity to write (X0*X1)^(2H)
as a combination of a derivative-ideal multiple of f and pure powers X_w^(3H). It concludes
that the transferred power lies in the null space of the Roth vanishing conditions at level 2.
-/

import P.Roth.E.EffectiveRothParameterReduction
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.CoordinateModels.D.DepthReductionViaFrobeniusEmbedding

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem exactWeight_mem_weightAtMost_of_le {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} {P : CoordPolynomial K dep} (hP : P ∈ exactWeight p dep K ω γ) (h : γ ≤ γ') : P ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hP a ha).le.trans h

private theorem weightAtMost_mono_2 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ}
    {γ γ' : ℝ} {P : CoordPolynomial K dep} (hP : P ∈ weightAtMost p dep K ω γ) (h : γ ≤ γ') : P ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hP a ha).trans h

private def pairToTripleCoordIndex (n : ℕ) (v : CoordIndex (constantBinaryDegreeVector n)) : CoordIndex (fun _ : Fin 3 => n) :=
    ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩

private theorem pairToTripleCoordIndex_injective (n : ℕ) : Function.Injective (pairToTripleCoordIndex n) := by
  rintro ⟨⟨i, j⟩, hvIdx⟩ ⟨⟨i', j'⟩, hw⟩ h
  have h1 : (Fin.castSucc i, j) = (Fin.castSucc i', j') := congrArg Subtype.val h
  have hi : i = i' := Fin.castSucc_injective _ (congrArg Prod.fst h1)
  have hj : j = j' := congrArg Prod.snd h1
  subst hi hj
  rfl

private theorem renamePairToTriple_mem_weightAtMost {p : ℕ} [Fact p.Prime] {n : ℕ} {γ : ℝ}
    {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n)}
    (hP : P ∈ weightAtMost p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ) :
    renamePairToTripleCoords p n P ∈ weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have hs : (renamePairToTripleCoords p n P).support = Finset.image
      (Finsupp.mapDomain (pairToTripleCoordIndex n)) P.support :=
    support_rename_of_injective (pairToTripleCoordIndex_injective n)
  rw [hs] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have hweightMap : indexWeight p (1 : Fin 3 → ℝ) (Finsupp.mapDomain (pairToTripleCoordIndex n) b) = indexWeight p (1 : Fin 2 → ℝ) b := by
    simp only [indexWeight, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index
        (h := fun (i : CoordIndex (fun _ : Fin 3 => n)) (c : ℕ) => c • ((1 : Fin 3 → ℝ) i.1.1 * coordWeight p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    rfl
  rw [hweightMap]
  exact mem_weightAtMost_iff.1 hP b hb

private theorem transferMap_X_eq_pow {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    (l : ι)
    (hl : 0 < dep l) : transferMap p dep K (X l) = X (⟨(l, 0), hl⟩ : CoordIndex dep) ^ p ^ (dep l - 1) := by
  rw [transferMap, aeval_X]
  exact congrArg (· ^ p ^ (dep l - 1))
      (PolynomialElimination.witt_variable_coeff_of_lt (p := p) (A := K) (⟨(l, 0), hl⟩ : CoordIndex dep))

private theorem renamePairToTriple_transferMap {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (g : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) :
    renamePairToTripleCoords p n (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) g) =
      transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (rename Fin.castSucc g) := by
  have hnPos : 0 < n := hn
  have h : (renamePairToTripleCoords p n).comp (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p)) =
      (transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p)).comp (rename Fin.castSucc) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, transferMap_X_eq_pow i hnPos, transferMap_X_eq_pow
        (Fin.castSucc i) hnPos]
    exact (map_pow (renamePairToTripleCoords p n) _ _).trans
        (congrArg (· ^ p ^ (n - 1)) (rename_X (pairToTripleCoordIndex n) _))
  exact DFunLike.congr_fun h g

private theorem indexWeight_single {ι : Type} {p : ℕ} {dep : ι → ℕ} (ω : ι → ℝ) (v : CoordIndex dep) (m : ℕ) :
    indexWeight p ω (Finsupp.single v m) = m * (ω v.1.1 * coordWeight p v) := by
  rw [indexWeight, Finsupp.weight_apply,
    Finsupp.sum_single_index (h := fun (i : CoordIndex dep) (c : ℕ) => c • (ω i.1.1 * coordWeight p i))
        (zero_smul _ _), nsmul_eq_mul]

private theorem transferMap_X_mem_exactWeight {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (ω : Fin 3 → ℝ)
    (l : Fin 3) :
    transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X l) ∈ exactWeight p (fun _ : Fin 3 => n)
            (PrimeCoordinates.PrimeFieldClosure p) ω (ω l) := by
  have hnPos : 0 < n := hn
  have hb : transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X l) =
      monomial (Finsupp.single (⟨(l, 0), hnPos⟩ : CoordIndex (fun _ : Fin 3 => n)) (p ^ (n - 1))) 1 := by
    rw [transferMap_X_eq_pow l hnPos]
    exact X_pow_eq_monomial
  refine mem_exactWeight_iff.2 fun a ha => ?_
  rw [hb] at ha
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  refine (indexWeight_single ω _ _).trans ?_
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  show ((p ^ (n - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = ω l
  rw [Nat.cast_pow, zero_add, pow_one, hpn]
  field_simp

private theorem transferMap_mem_weightAtMost_of_totalDegree_le {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) {g : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)}
    {m : ℕ} (hg : g.totalDegree ≤ m) : transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) g ∈ weightAtMost p (constantBinaryDegreeVector n)
        (PrimeCoordinates.PrimeFieldClosure p) 1 m := by
  rw [← sum_homogeneousComponent g, map_sum]
  refine Submodule.sum_mem _ fun i hi => exactWeight_mem_weightAtMost_of_le
    (homogeneous_lift_exactWeight (fun _ => hn) (homogeneousComponent_isHomogeneous i g)) ?_
  have := Finset.mem_range.1 hi
  exact_mod_cast (by omega : i ≤ m)

private theorem submodule_mul_le_mul_of_le {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

private theorem mul_mem_mul_weightAtMost_add {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    {M : Submodule K (CoordPolynomial K fun _ : Fin 3 => n)} {a b : ℝ} {N c : CoordPolynomial K fun _ : Fin 3 => n}
    (hN : N ∈ M * weightAtMost p (fun _ : Fin 3 => n) K 1 a) (hc : c ∈ weightAtMost p (fun _ : Fin 3 => n) K 1 b) :
    N * c ∈ M * weightAtMost p (fun _ : Fin 3 => n) K 1 (a + b) := by
  have h : M * weightAtMost p (fun _ : Fin 3 => n) K 1 a * weightAtMost p (fun _ : Fin 3 => n) K 1 b ≤
      M * weightAtMost p (fun _ : Fin 3 => n) K 1 (a + b) := by
    rw [mul_assoc]
    exact submodule_mul_le_mul_of_le le_rfl (Submodule.mul_le.2 fun x hx y hy => mul_mem_weightAtMost hx hy)
  exact h (Submodule.mul_mem_mul hN hc)

private theorem relationSpace_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : CoordinateFamily p Unit (CoordPolynomial K fun _ : Fin 3 => n)) (h : k ≤ k') : relationSpace p K n k r ≤ relationSpace p K n k' r := by
  refine Submodule.map_mono (inf_le_inf_left _ fun x hx => weightAtMost_mono_2 hx ?_)
  exact_mod_cast h

theorem xyPower_mem_null_of_derivative_relations (hB : MonomialBezoutIdentities) {p : ℕ} [Fact p.Prime] {n k K e H δ : ℕ}
    {c lam s γ₀ : ℝ}
    {F : MvPolynomial (Fin 2) ℤ} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantBinaryDegreeVector n)}
        {f : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)}
    {τ : Fin 3 → ℝ} (hn : 1 ≤ n) (hfNeZero : f ≠ 0) (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H)
        (hk : 5 * H + e ≤ k)
    (hQ : Q ∈ exactWeight p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) 1 e)
        (hfDerivIdeal : transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) f ∈ derivativeIdeal p c Q)
    (h0 : ∀ I : WittMultiIndex (constantBinaryDegreeVector n), indexWeight p 1 I ≤ c →
      ∃ P ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k (wittGraphRelationFamily p n F) τ (rothVanishingThresholds γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => transferMap p _ _ (MvPolynomial.map (Int.castRingHom _) (rothCoordinateMonomials j f)) ^ rothMonomialExponents K
          (3 * H) j f) 1,
        renamePairToTripleCoords p n
            (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K * D p (PrimeCoordinates.PrimeFieldClosure p) I Q) - P ∈
          relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (K + e) (wittGraphRelationFamily p n F) * weightAtMost p (fun _ : Fin 3 => n)
              (PrimeCoordinates.PrimeFieldClosure p) 1 (K + e))
    (hTauNonneg : τ 0 ≤ (1 + s) * lam) (hτ1 : τ 1 ≤ (1 + s) * lam) :
    transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) ∈
      null p (PrimeCoordinates.PrimeFieldClosure p) n k (wittGraphRelationFamily p n F) τ (rothVanishingThresholds γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => transferMap p _ _ (MvPolynomial.map (Int.castRingHom _) (rothCoordinateMonomials j f)) ^ rothMonomialExponents K
          (3 * H) j f) 2 := by
  have hkReal : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hXYExactWeight : ∀ ω : Fin 3 → ℝ, transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) ∈
      exactWeight p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) ω (((2 * H : ℕ) : ℝ) * (ω 0 + ω 1)) := fun ω => by
    rw [map_mul]
    exact weightedHomog_pow_mem (weightedHomog_mul_mem (transferMap_X_mem_exactWeight hn ω 0) (transferMap_X_mem_exactWeight hn ω 1)) _
  have core : ∀ a : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p), a.totalDegree ≤ 4 * H →
      renamePairToTripleCoords p n (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f))) ∈
        (relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittGraphRelationFamily p n F) ⊔
          null p (PrimeCoordinates.PrimeFieldClosure p) n k (wittGraphRelationFamily p n F) τ (rothVanishingThresholds γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => transferMap p _ _ (MvPolynomial.map (Int.castRingHom _) (rothCoordinateMonomials j f)) ^ rothMonomialExponents
              K (3 * H) j f) 1) *
          weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
    intro a ha
    have hfe : transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) f ∈ exactWeight p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) 1 δ :=
      homogeneous_lift_exactWeight (fun _ => hn) hf
    have hSpanMem := mem_span_derivative_products hQ hfe hfDerivIdeal
    set c₀ := transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f)) = c₀ * transferMap p (constantBinaryDegreeVector n)
        (PrimeCoordinates.PrimeFieldClosure p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) f = B at hSpanMem ⊢
    induction hSpanMem using Submodule.span_induction with
    | zero => rw [mul_zero c₀, map_zero (renamePairToTripleCoords p n)]; exact Submodule.zero_mem _
    | add x y _ _ hx hy
        => rw [mul_add c₀ x y, map_add (renamePairToTripleCoords p n)]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx
        => rw [mul_smul_comm r c₀ x, map_smul
        (renamePairToTripleCoords p n)]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := renamePairToTripleCoords p n (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (X 1 ^ (H - δ - K) * a) * A)
          with hC
      have hX1PowSplit : (X 1 : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) ^ (H - δ) = X 1 ^ K * X 1 ^
          (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : renamePairToTripleCoords p n (c₀ * (D p (PrimeCoordinates.PrimeFieldClosure p) I Q * A)) =
          renamePairToTripleCoords p n (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K * D p (PrimeCoordinates.PrimeFieldClosure p) I Q)
              * C := by
        rw [hC, ← map_mul (renamePairToTripleCoords p n), hc₀, hX1PowSplit]
        refine congrArg (renamePairToTripleCoords p n) ?_
        simp only [map_mul, map_pow]
        ring
      have hCWeight : C ∈ weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine renamePairToTriple_mem_weightAtMost
            (weightAtMost_mono_2 (mul_mem_weightAtMost (transferMap_mem_weightAtMost_of_totalDegree_le hn (m := H - δ - K + 4 * H) ?_) hA) ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel
          (renamePairToTripleCoords p n
          (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K * D p (PrimeCoordinates.PrimeFieldClosure p) I Q)) P,
        add_mul _ P C]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := mul_mem_mul_weightAtMost_add hR hCWeight
        have h2 : relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (K + e) (wittGraphRelationFamily p n F) * weightAtMost p
            (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1
            ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittGraphRelationFamily p n F) * weightAtMost p (fun _ : Fin 3 => n)
                (PrimeCoordinates.PrimeFieldClosure p) 1 k :=
          submodule_mul_le_mul_of_le (relationSpace_mono _ (by omega)) fun x hx => weightAtMost_mono_2 hx (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this)
        exact submodule_mul_le_mul_of_le le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (weightAtMost_mono_2 hCWeight ?_)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (PrimeCoordinates.PrimeFieldClosure p) f δ H hfNeZero hf
      (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) ∈
        (Submodule.span
            (PrimeCoordinates.PrimeFieldClosure p)
            {transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Fin.castSucc w)) ^ (3 * H)} ⊔
          relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittGraphRelationFamily p n F) ⊔
          null p (PrimeCoordinates.PrimeFieldClosure p) n k (wittGraphRelationFamily p n F) τ (rothVanishingThresholds γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => transferMap p _ _ (MvPolynomial.map (Int.castRingHom _) (rothCoordinateMonomials j f)) ^ rothMonomialExponents
              K (3 * H) j f) 1) *
          weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
    intro w a b ha hb hw
    have hE : transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) =
        renamePairToTripleCoords p n (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f))) +
          transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Fin.castSucc w)) ^ (3 * H) *
            renamePairToTripleCoords p n (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) b) := by
      have e1 : transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H) =
          renamePairToTripleCoords p n (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [renamePairToTriple_transferMap hn]
        simp
      have e2 : renamePairToTripleCoords p n (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p) (X w ^ (3 * H))) =
          transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Fin.castSucc w)) ^ (3 * H) := by
        rw [renamePairToTriple_transferMap hn]
        simp
      rw [e1, hw, map_add, map_add, map_mul (transferMap p (constantBinaryDegreeVector n) (PrimeCoordinates.PrimeFieldClosure p)) b, map_mul
          (renamePairToTripleCoords p n), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _
        (submodule_mul_le_mul_of_le (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (renamePairToTriple_mem_weightAtMost (weightAtMost_mono_2 (transferMap_mem_weightAtMost_of_totalDegree_le hn hb) ?_))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩)
  · refine exactWeight_mem_weightAtMost_of_le (hXYExactWeight 1) ?_
    simp only [Pi.one_apply]
    push_cast
    nlinarith
  · refine exactWeight_mem_weightAtMost_of_le (hXYExactWeight τ) ?_
    show ((2 * H : ℕ) : ℝ) * (τ 0 + τ 1) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hTauNonneg hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p)
          (MvPolynomial.map (Int.castRingHom _) (rothCoordinateMonomials 1 0)) ^
          rothMonomialExponents K (3 * H) 1 0 = transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Fin.castSucc 0)) ^
              (3 * H) := by
        show transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p)
            (MvPolynomial.map (Int.castRingHom _) (X 0)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p)
          (MvPolynomial.map (Int.castRingHom _) (rothCoordinateMonomials 1 1)) ^
          rothMonomialExponents K (3 * H) 1 1 = transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Fin.castSucc 1)) ^
              (3 * H) := by
        show transferMap p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p)
            (MvPolynomial.map (Int.castRingHom _) (X 1)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h

end ArithBounds.RothTheorem2

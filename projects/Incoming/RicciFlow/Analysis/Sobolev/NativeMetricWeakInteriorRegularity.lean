/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryInteriorRegularity

/-! # Interior derivatives for native weak solutions in a smooth moving metric -/
noncomputable section
open Bundle Manifold MeasureTheory Filter Function Set
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- A geometry-first local bound for spatial Hessians and the actual weak time derivative. -/
def nativeMetricWeakInteriorRegularityContract
    (g₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (lo hi : ℝ) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (c d : ℝ) (O₀ : Set Eucl) : Prop :=
  let ν := volume.restrict (Icc lo hi)
  let μO := (volume : Measure Eucl).restrict O
  let μProd := ν.prod μO
  let ν₀ := (volume.restrict (Icc c d)).prod ((volume : Measure Eucl).restrict O₀)
  let Q := (chartRestrictionLp g₀ α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g₀)
  let ρ := fun t y => densityOnEuclid (I := I) (g t) α y
  let A := fun t i j y => weightedInvGramOnEuclid (I := I) (g t) α i j y
  ∃ N : ℝ, 1 ≤ N ∧
    ∀ (V : Lp (TensorH1Compl g₀ 0 0) 2 ν) (f : Lp ℝ 2 μProd),
      let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν V)
      let DU := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        ((scalarChartPartial g₀ α hO hOc hOs i).compLpL 2 ν V)
      (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo lo hi ×ˢ O →
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μProd) =
          (∑ i, ∑ j, ∫ p, A p.1 i j p.2 * DU i p *
            fderiv ℝ (fun z => φ z / ρ z.1 z.2) p
              (0, EuclideanSpace.single j 1) ∂μProd) - ∫ p, f p * φ p ∂μProd) →
      ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 ν₀,
        ∃ Dt : Lp ℝ 2 ν₀,
          (‖Dt‖ ^ 2 + (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤ N * (‖V‖ ^ 2 + ‖f‖ ^ 2)) ∧
          (∀ i j, ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv j
            (fun y => Hess i j (t, y)) (fun y => DU i (t, y)) O₀) ∧
          (∀ᵐ t ∂volume.restrict (Icc c d), MemWkp 2 2 (fun y => U (t, y)) O₀) ∧
          (Dt =ᵐ[ν₀] fun p => (ρ p.1 p.2)⁻¹ *
            (∑ i, ∑ j, (A p.1 i j p.2 * Hess i j p +
              fderiv ℝ (fun y => A p.1 i j y) p.2 (EuclideanSpace.single j 1) * DU i p)) +
                f p) ∧
          ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo c d ×ˢ O₀ →
            Integrable (fun p => U p * fderiv ℝ φ p (1, 0)) ν₀ ∧
            Integrable (fun p => Dt p * φ p) ν₀ ∧
            (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, Dt p * φ p ∂ν₀

section
open private exists_native_normalized_hessian metric_nirenberg_coefficients
  metric_invGram_coercivity metric_density_smooth_nonzero metric_inner_coefficient_bounds
  normalized_time_derivative coefficient_flux_exists coefficient_flux_sum_integral
  compact_product_memLp_top nativeMetricFamily smallerLp smallerLp_coeFn smallerLp_norm
  smallerLp_integral inner_product_measure from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryInteriorRegularity

set_option maxHeartbeats 1200000 in
-- Retained default-limit exhaustion; explicit flux conversion avoids the larger limits.
/-- Native weak solutions for a smooth moving metric gain two space and one time derivatives. -/
theorem native_metric_weak_interior_regularity (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) (lo hi : ℝ) (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) (α : M) (O : Set Eucl)
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (c d : ℝ) (hlc : lo < c) (hdh : d < hi)
    (O₀ : Set Eucl) (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O) :
    nativeMetricWeakInteriorRegularityContract g₀ g lo hi α hO hOc hOs c d O₀ := by
  classical
  unfold nativeMetricWeakInteriorRegularityContract
  intro ν μO μProd ν₀ Q ρ A
  obtain ⟨hAi, hAd, hAc, hAD⟩ := metric_nirenberg_coefficients hg hKD α hO hOs
  obtain ⟨lam, hlam, hcoer⟩ := metric_invGram_coercivity hg hKD α hOc hOs
  obtain ⟨hS, hr, hrne⟩ := metric_density_smooth_nonzero hg α
  obtain ⟨Ch, hCh, hbound⟩ := exists_native_normalized_hessian g₀ α hO hOc hOs hlt hlc hdh
    (fun t i j => invGramOnEuclid (g t) α i j) hAi hAd hAc hAD
    hS (prod_mono hKD hOs) hr hrne hO₀ hO₀O hlam hcoer
  have hKD₀ : Icc c d ⊆ D.regular := (Icc_subset_Icc hlc.le hdh.le).trans hKD
  obtain ⟨hrinv, hA₀, hDA₀, hAs₀⟩ :=
    metric_inner_coefficient_bounds hg hKD₀ α hO hOc hOs hO₀ hO₀O
  have hρ₀ : ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => ρ p.1 p.2) (Ioo c d ×ˢ O₀) :=
    hr.mono (prod_mono (Ioo_subset_Icc_self.trans hKD₀)
      (subset_closure.trans (hO₀O.trans (subset_closure.trans hOs))))
  have hρne₀ : ∀ p ∈ Ioo c d ×ˢ O₀, ρ p.1 p.2 ≠ 0 := fun p hp =>
    (densityOnEuclid_pos (g p.1) α (hOs (subset_closure (hO₀O (subset_closure hp.2))))).ne'
  obtain ⟨Ct, hCt, htime⟩ := normalized_time_derivative hO₀
    (fun i j p => A p.1 i j p.2) hρ₀ hρne₀ hrinv hA₀ hDA₀ hAs₀
  let Nold := 1 + ∑ i, ‖scalarChartPartial g₀ α hO hOc hOs i‖^2
  have hNold : 0 ≤ Nold := add_nonneg zero_le_one
    (Finset.sum_nonneg fun i _ => sq_nonneg _)
  let N := 1 + Ch + Ct * (Ch + Nold)
  have hN : 1 ≤ N :=
    (le_add_of_nonneg_right hCh).trans
      (le_add_of_nonneg_right (mul_nonneg hCt (add_nonneg hCh hNold)))
  refine ⟨N, hN, ?_⟩
  intro V F U DU hw
  have hcoef (i j : Fin (Module.finrank ℝ E)) :
      MemLp (fun p : ℝ × Eucl => A p.1 i j p.2) ∞ μProd :=
    compact_product_memLp_top hO.measurableSet hOc
      ((weightedInvGramOnEuclid_family_contDiffOn (G := nativeMetricFamily D g)
        hg hKD α (show closure O ⊆ toEuclidean (E := E) '' interior
          (extChartAt I α).target by
            simpa only [Chart.chartTargetEuclid,
              (isOpen_extChartAt_target (I := I) α).interior_eq] using hOs) i j).continuousOn)
  obtain ⟨P, hP⟩ := coefficient_flux_exists (Y := ℝ × Eucl) (μ := μProd)
    (ι := Fin (Module.finrank ℝ E)) (fun i j p => A p.1 i j p.2) hcoef DU
  have hρouter : ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => ρ p.1 p.2)
      (Ioo lo hi ×ˢ O) :=
    hr.mono (prod_mono (Ioo_subset_Icc_self.trans hKD) (subset_closure.trans hOs))
  have hρneOuter : ∀ p ∈ Ioo lo hi ×ˢ O, ρ p.1 p.2 ≠ 0 := fun p hp =>
    (densityOnEuclid_pos (g p.1) α (hOs (subset_closure hp.2))).ne'
  have hnormalized : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo lo hi ×ˢ O →
      (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μProd) =
        (∑ j, ∫ p, P j p * fderiv ℝ (fun z => φ z / ρ z.1 z.2) p
          (0, EuclideanSpace.single j 1) ∂μProd) - ∫ p, F p * φ p ∂μProd := by
    intro φ hφ hφc hφs
    let ψ := fun p : ℝ × Eucl => φ p / ρ p.1 p.2
    have hsupp : tsupport ψ ⊆ tsupport φ := by
      simpa only [ψ, div_eq_mul_inv] using
        (tsupport_mul_subset_left (f := φ) (g := fun p => (ρ p.1 p.2)⁻¹))
    have hψc : HasCompactSupport ψ := hφc.of_isClosed_subset (isClosed_tsupport ψ) hsupp
    have hψ : ContDiff ℝ ∞ ψ :=
      (hφ.contDiffOn.div hρouter hρneOuter).contDiff_of_tsupport_subset
        (isOpen_Ioo.prod hO) (hsupp.trans hφs)
    have he := coefficient_flux_sum_integral (μ := μProd)
      (fun i j p => A p.1 i j p.2) hcoef DU P hP hψ hψc
    exact (hw φ hφ hφc hφs).trans
      (congrArg (fun z : ℝ => z - ∫ p, F p * φ p ∂μProd) he.symm)
  obtain ⟨Hess, hHess, hHweakRaw, hWRaw⟩ := hbound V F P hP hnormalized
  have htimele : volume.restrict (Icc c d) ≤ ν :=
    Measure.restrict_mono (Icc_subset_Icc hlc.le hdh.le) le_rfl
  have hspacele : volume.restrict O₀ ≤ μO :=
    Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl
  have hHweak : ∀ i j, ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv j
      (fun y => Hess i j (t, y)) (fun y => DU i (t, y)) O₀ := by
    intro i j
    have hDU := Lp.uncurry_compLpL_coeFn (𝕜 := ℝ)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (scalarChartPartial g₀ α hO hOc hOs i) V
    filter_upwards [hHweakRaw i j, hDU.filter_mono (ae_mono htimele)] with t ht hdt
    exact ht.congr_ae ((hdt.filter_mono (ae_mono hspacele)).symm) EventuallyEq.rfl
  have hW : ∀ᵐ t ∂volume.restrict (Icc c d), MemWkp 2 2 (fun y => U (t, y)) O₀ := by
    have hUslice := Lp.uncurry_compLpL_coeFn (𝕜 := ℝ)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) Q V
    filter_upwards [hWRaw, hUslice.filter_mono (ae_mono htimele)] with t ht hut
    exact (MemWkp_congr_ae (by norm_num : (1 : ℝ≥0∞) ≤ 2) hO₀
      ((hut.filter_mono (ae_mono hspacele)).symm)).mp ht
  have hdata0 : (∑ i, ‖DU i‖^2) + ‖F‖^2 ≤ Nold * (‖V‖^2 + ‖F‖^2) := by
    have hn (i : Fin (Module.finrank ℝ E)) :
        ‖DU i‖ ≤ ‖scalarChartPartial g₀ α hO hOc hOs i‖ * ‖V‖ := by
      dsimp only [DU]
      rw [LinearIsometry.norm_map]
      exact (((scalarChartPartial g₀ α hO hOc hOs i).compLpL 2 ν).le_opNorm V).trans
        (mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.norm_compLpL_le _) (norm_nonneg V))
    have hs : (∑ i, ‖DU i‖^2) ≤
        (∑ i, ‖scalarChartPartial g₀ α hO hOc hOs i‖^2) * ‖V‖^2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ =>
        (pow_le_pow_left₀ (norm_nonneg _) (hn i) 2).trans_eq (mul_pow _ _ _)
    have hnonneg : 0 ≤ ∑ i, ‖scalarChartPartial g₀ α hO hOc hOs i‖^2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hm := mul_nonneg hnonneg (sq_nonneg ‖F‖)
    dsimp only [Nold]
    nlinarith only [hs, hm, sq_nonneg ‖V‖]
  have hle : ν₀ ≤ μProd := Measure.prod_mono htimele hspacele
  have hres : ν₀ = μProd.restrict (Icc c d ×ˢ O₀) :=
    inner_product_measure (Icc_subset_Icc hlc.le hdh.le) (subset_closure.trans hO₀O)
  let U₀ := smallerLp hle U
  let f := smallerLp hle F
  let V₀ := fun i => smallerLp hle (DU i)
  let P₀ := fun j => smallerLp hle (P j)
  have hU₀ : U₀ =ᵐ[ν₀] U := smallerLp_coeFn hle U
  have hf : f =ᵐ[ν₀] F := smallerLp_coeFn hle F
  have hV₀ (i) : V₀ i =ᵐ[ν₀] DU i := smallerLp_coeFn hle (DU i)
  have hP₀ : ∀ j, P₀ j =ᵐ[ν₀] fun p => ∑ i, A p.1 i j p.2 * V₀ i p := by
    intro j
    filter_upwards [smallerLp_coeFn hle (P j), (hP j).filter_mono (ae_mono hle),
      ae_all_iff.mpr hV₀] with p hp hpj hv
    exact hp.trans (hpj.trans (Finset.sum_congr rfl fun i _ =>
      congrArg (fun z : ℝ => A p.1 i j p.2 * z) (hv i).symm))
  have hH₀ : ∀ i j, ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv j
      (fun x => Hess i j (t, x)) (fun x => V₀ i (t, x)) O₀ := by
    intro i j
    filter_upwards [hHweak i j, Measure.ae_ae_of_ae_prod (hV₀ i)] with t ht hvt
    have hvt' : (fun x => V₀ i (t, x)) =ᵐ[volume.restrict O₀]
        fun x => DU i (t, x) := hvt
    exact ht.congr_ae hvt'.symm EventuallyEq.rfl
  have hnormweak : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo c d ×ˢ O₀ →
      (∫ p, U₀ p * fderiv ℝ φ p (1, 0) ∂ν₀) =
        (∑ i, ∑ j, ∫ p, A p.1 i j p.2 * V₀ i p *
          fderiv ℝ (fun z => φ z / ρ z.1 z.2) p
            (0, EuclideanSpace.single j 1) ∂ν₀) - ∫ p, f p * φ p ∂ν₀ := by
    intro φ hφ hφc hφs
    let ψ := fun p : ℝ × Eucl => φ p / ρ p.1 p.2
    have hsupp : tsupport ψ ⊆ tsupport φ := by
      simpa only [ψ, div_eq_mul_inv] using
        (tsupport_mul_subset_left (f := φ) (g := fun p => (ρ p.1 p.2)⁻¹))
    have hψc : HasCompactSupport ψ := hφc.of_isClosed_subset (isClosed_tsupport ψ) hsupp
    have hψ : ContDiff ℝ ∞ ψ :=
      (hφ.contDiffOn.div hρ₀ hρne₀).contDiff_of_tsupport_subset
        (isOpen_Ioo.prod hO₀) (hsupp.trans hφs)
    have hφC : tsupport φ ⊆ Icc c d ×ˢ O₀ :=
      hφs.trans (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hweakφ := hnormalized φ hφ hφc
      (hφs.trans (prod_mono (Ioo_subset_Ioo hlc.le hdh.le) (subset_closure.trans hO₀O)))
    have hleft := smallerLp_integral hle hres U (k := fun p => fderiv ℝ φ p (1, 0))
      (subset_closure.trans ((tsupport_fderiv_apply_subset ℝ (1, 0)).trans hφC))
    have hright := smallerLp_integral hle hres F (k := φ) (subset_closure.trans hφC)
    have hflux := coefficient_flux_sum_integral (fun i j p => A p.1 i j p.2)
      hA₀ V₀ P₀ hP₀ hψ hψc
    have hfluxres : (∑ j, ∫ p, P₀ j p *
        fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂ν₀) =
        ∑ j, ∫ p, P j p * fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂μProd := by
      apply Finset.sum_congr rfl
      intro j _
      exact smallerLp_integral hle hres (P j)
        (k := fun p => fderiv ℝ ψ p (0, EuclideanSpace.single j 1)) (subset_closure.trans
        ((tsupport_fderiv_apply_subset ℝ (0, EuclideanSpace.single j 1)).trans
          (hsupp.trans hφC)))
    rw [← hflux, hfluxres, hright, hleft]
    exact hweakφ
  have hDt := htime U₀ f V₀ Hess hH₀ hnormweak
  obtain ⟨Dt, hDtnorm, hDteq, hDtweak⟩ := hDt
  have hDUnorm : (∑ i, ‖V₀ i‖^2) ≤ ∑ i, ‖DU i‖^2 :=
    Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (DU i)) 2
  have hfnorm : ‖f‖^2 ≤ ‖F‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle F) 2
  refine ⟨Hess, Dt, ?_, hHweak, hW, ?_, ?_⟩
  · have hm1 := mul_le_mul_of_nonneg_left hHess hCt
    have hm2 := mul_le_mul_of_nonneg_left (hDUnorm.trans (le_refl _)) hCt
    have hm3 := mul_le_mul_of_nonneg_left hfnorm hCt
    have hm4 := mul_le_mul_of_nonneg_left hdata0 hCt
    dsimp only [N]
    nlinarith only [hDtnorm, hm1, hm2, hm3, hm4, hHess, sq_nonneg ‖V‖, sq_nonneg ‖F‖]
  · filter_upwards [hDteq, hf, ae_all_iff.mpr hV₀] with p hp hfp hvp
    refine hp.trans ?_
    rw [hfp]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hvp i]
  · intro φ hφ hφc hφs
    obtain ⟨hI, hJ, hEq⟩ := hDtweak φ hφ hφc hφs
    have heq : (fun p => U₀ p * fderiv ℝ φ p (1, 0)) =ᵐ[ν₀]
        fun p => U p * fderiv ℝ φ p (1, 0) :=
      hU₀.mono fun p hp => congrArg (fun z : ℝ => z * fderiv ℝ φ p (1, 0)) hp
    exact ⟨hI.congr heq, hJ, (integral_congr_ae heq).symm.trans hEq⟩

end

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end

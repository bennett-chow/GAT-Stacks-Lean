/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellVolume.Fibers
import RicciFlow.CheegerNaber2015.PoissonHessian.ChartMeasure
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Multiplicity

/-! The metric area formula with the actual finite degree of a marked quotient chart. -/
noncomputable section
open Set Manifold Metric MeasureTheory Function
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Integral.Measure Metric.SplitCone HarmonicRadius
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  {Q : RoundSphereQuotient V 3} {g : SmoothRiemannianMetric (𝓡 4) M}
  {p : M} {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}

/-- The zeroth-order metric bound controls the true length stretch in the Cartesian
cover before evaluating the volume Jacobian. -/
theorem IsMarkedC1RoundShellApproximation.elliptic_on_lift {A B ε a b : ℝ}
    (h : IsMarkedC1RoundShellApproximation Q g p A B ε e) (hε : 0 ≤ ε) (hε' : ε < 1)
    (ha : A ≤ a) (hb : b ≤ B) :
    IsUniformlyEllipticOn g (e ∘ roundShellCover Q) (openCartesianAnnulus a b)
      (Real.sqrt (1-ε)) (Real.sqrt (1+ε)) := by
  let f := e ∘ roundShellCover Q
  have H (x : V) (hx : x ∈ openCartesianAnnulus a b) (v : V) :
      |pullbackMetricCoefficients g f x v v - ‖v‖^2| ≤ ε * ‖v‖^2 := by
    let T := pullbackMetricCoefficients g f x - cartesianFlatMetric
    have he := (h.cartesian x (ha.trans hx.1.le) (hx.2.le.trans hb)).1.le
    calc
      _ = ‖T v v‖ := by
        change |_ - ‖v‖^2| = |_ - ⟪v,v⟫_ℝ|
        rw [real_inner_self_eq_norm_sq]; rfl
      _ ≤ ‖T v‖ * ‖v‖ := (T v).le_opNorm v
      _ ≤ ε * ‖v‖^2 := by
        rw [sq,← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((T.le_opNorm v).trans
          (mul_le_mul_of_nonneg_right he (norm_nonneg _))) (norm_nonneg _)
  refine ⟨Real.sqrt_pos.mpr (by linarith),Real.sqrt_nonneg _,?_,?_⟩
  · intro x hx v
    rw [Real.sq_sqrt (by linarith)]
    change _ ≤ pullbackMetricCoefficients g f x v v
    linarith [(abs_le.mp (H x hx v)).1]
  · intro x hx v
    rw [Real.sq_sqrt (by linarith)]
    change pullbackMetricCoefficients g f x v v ≤ _
    linarith [(abs_le.mp (H x hx v)).2]

private theorem locallyInjective_of_elliptic {f : V → M} {U : Set V} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U) {m L : ℝ} (h : IsUniformlyEllipticOn g f U m L) :
    IsLocallyInjective (U.domRestrict f) := by
  intro x
  let D := mfderiv (𝓡 4) (𝓡 4) f x.val
  have hinj : Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hv'
    have h₀ := h.lower x.val x.property v
    change _ ≤ g.inner _ (D v) (D v) at h₀
    change D v = 0 at hv
    rw [hv,map_zero] at h₀
    exact (not_lt_of_ge h₀) (mul_pos (sq_pos_of_pos h.lower_pos)
      (sq_pos_of_pos (norm_pos_iff.mpr hv')))
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) rfl).mp hinj
  obtain ⟨φ,hx,hagree⟩ :=
    DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      hU x.property hf
      ⟨(LinearEquiv.ofBijective D.toLinearMap ⟨hinj,hsurj⟩).toContinuousLinearEquiv,rfl⟩
  refine ⟨Subtype.val ⁻¹' φ.source,φ.open_source.preimage continuous_subtype_val,hx,?_⟩
  intro u hu v hv huv
  exact Subtype.ext (φ.injOn hu hv ((hagree hu).symm.trans (huv.trans (hagree hv))))

variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
section BorelCover
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- Two-sided comparison for the Riemannian volume of the image of an actual marked
radial band. Its exact multiplicity is the order of the first chart's group. -/
private theorem volume_image_bounds_borel {A B ε a b : ℝ}
    (h : IsMarkedC1RoundShellApproximation Q g p A B ε e) (hε : 0 ≤ ε) (hε' : ε < 1)
    (ha' : 0 ≤ a) (ha : A ≤ a) (hb : b ≤ B) :
    let K := (openCartesianAnnulus a b : Set V)
    let P := e '' openRoundShell Q a b
    let c := (Nat.card Q.Γ : ℝ≥0∞)
    ENNReal.ofReal ((1-ε)^2) * volume K ≤ c * riemannianVolumeMeasure (𝓡 4) M g P ∧
      c * riemannianVolumeMeasure (𝓡 4) M g P ≤ ENNReal.ofReal ((1+ε)^2) * volume K := by
  classical
  intro K P c
  let f := e ∘ roundShellCover Q
  have hK : IsOpen K := (openCartesianAnnulus a b).isOpen
  have hS : openRoundShell Q a b ⊆ e.source := fun z hz => h.source ⟨ha.trans hz.1.le,
    hz.2.le.trans hb⟩
  have hp : IsOpen P := e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (isOpen_openRoundShell Q a b) hS
  have hpre : MapsTo (roundShellCover Q) K e.source := fun x hx =>
    hS (image_roundShellCover_openCartesianAnnulus Q ha' ▸ mem_image_of_mem _ hx)
  have hsm : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f K := e.contMDiffOn.comp ((roundShellCover_smooth Q).mono
    (fun _ hx => norm_ne_zero_iff.mp (ha'.trans_lt hx.1).ne')) hpre
  have hell := h.elliptic_on_lift hε hε' ha hb
  have hfib (y : M) : {x : V | x ∈ K ∧ f x = y}.encard.toENNReal = P.indicator (fun _ => c) y := by
    by_cases hy : y ∈ P
    · rw [indicator_of_mem hy]
      obtain ⟨z,hz,rfl⟩ := hy
      rw [show {x : V | x ∈ K ∧ f x = e z}.encard = Nat.card Q.Γ from
        encard_marked_shell_fiber Q e ha' hS z hz]
      simp [c]
    · rw [indicator_of_notMem hy]
      have h0 : {x : V | x ∈ K ∧ f x = y} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx,rfl⟩
        exact hy ⟨_,image_roundShellCover_openCartesianAnnulus Q ha' ▸ mem_image_of_mem _ hx,rfl⟩
      simp [h0]
  have H := lintegral_encard_fiber_eq_lintegral_paramDensity g hK hK.measurableSet
    (Subset.rfl (s := K)) (hsm.of_le (by simp)) (locallyInjective_of_elliptic hK hsm hell)
  simp_rw [hfib] at H
  rw [lintegral_indicator hp.measurableSet,lintegral_const,Measure.restrict_apply_univ] at H
  let d : ℝ := Measure.addHaarScalarFactor (modelHaar (E := V)) volume
  have hd : 0 ≤ d := NNReal.coe_nonneg _
  have hHaar : modelHaar (E := V) = ENNReal.ofReal d • (volume : Measure V) := by
    let B := stdOrthonormalBasis ℝ V
    dsimp [d]
    rw [modelHaar_addHaarScalarFactor_eq_abs_det B]
    exact modelHaar_eq_det_smul_volume B
  rw [H,hHaar,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hj (x : V) (hx : x ∈ K) := PoissonHessian.normalized_paramDensity_bounds hell hx
  have he (s : ℝ) (hs : 0 ≤ s) : Real.sqrt s ^ 4 = s^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hs]
  have h₀ : 0 ≤ 1-ε := by linarith
  have h₁ : 0 ≤ 1+ε := by linarith
  constructor
  · rw [← Measure.restrict_apply_univ (μ := volume) (s := K),← lintegral_const]
    apply setLIntegral_mono' hK.measurableSet
    intro x hx
    rw [← ENNReal.ofReal_mul hd]
    exact ENNReal.ofReal_le_ofReal ((he _ h₀) ▸ (hj x hx).1)
  · rw [← Measure.restrict_apply_univ (μ := volume) (s := K),← lintegral_const]
    apply setLIntegral_mono' hK.measurableSet
    intro x hx
    rw [← ENNReal.ofReal_mul hd]
    exact ENNReal.ofReal_le_ofReal ((he _ h₁) ▸ (hj x hx).2)

end BorelCover

/-- The finite-degree volume comparison in the caller’s Euclidean Borel structure. -/
theorem IsMarkedC1RoundShellApproximation.volume_image_bounds
    [mV : MeasurableSpace V] [bV : BorelSpace V] {A B ε a b : ℝ}
    (h : IsMarkedC1RoundShellApproximation Q g p A B ε e) (hε : 0 ≤ ε) (hε' : ε < 1)
    (ha' : 0 ≤ a) (ha : A ≤ a) (hb : b ≤ B) :
    let K := (openCartesianAnnulus a b : Set V)
    let P := e '' openRoundShell Q a b
    let c := (Nat.card Q.Γ : ℝ≥0∞)
    ENNReal.ofReal ((1-ε)^2) * volume K ≤ c * riemannianVolumeMeasure (𝓡 4) M g P ∧
      c * riemannianVolumeMeasure (𝓡 4) M g P ≤ ENNReal.ofReal ((1+ε)^2) * volume K := by
  have hm : mV = borel V := bV.measurable_eq
  subst mV
  exact volume_image_bounds_borel h hε hε' ha' ha hb

end DifferentialGeometry.FourManifold

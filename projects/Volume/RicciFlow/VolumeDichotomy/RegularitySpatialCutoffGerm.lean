/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoff
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncationProfile

/-! # Actual support and eventual native weak-error identities of the spatial cutoff -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- The actual cutoff is jointly smooth strictly before the outer time Q. -/
theorem regularitySpatialCutoff_joint_smooth (hn : normalizedGradientRicciSoliton g f)
    {Q : ℝ} (hQ : 0 < Q) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry
      (regularitySpatialCutoff hn Q χ R)) (Iio Q ×ˢ (univ : Set M)) := by
  intro p hp
  have ht := (div_lt_one hQ).mpr (show p.1 < Q from hp.1)
  have hF : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => scalarCanonicalPotential hn (z.1/Q) z.2) p :=
    (scalarCanonicalPotential_joint_smoothAt hn ht p.2).comp p
      ((contMDiffAt_fst.div_const Q).prodMk contMDiffAt_snd)
  exact (hχ.contMDiff.contMDiffAt.comp p (hF.div_const R)).contMDiffWithinAt

/-- One genuine compact set contains all spatial cutoff supports up to b<Q.
The construction uses properness and monotonicity of the actual uncentered potential. -/
theorem regularitySpatialCutoff_uniform_support [NeZero (Module.finrank ℝ E)]
    (hn : normalizedGradientRicciSoliton g f) {Q b R : ℝ} (hQ : 0 < Q) (hb : b < Q)
    (hR : 0 < R) {χ : ℝ → ℝ} (hχ : ∀ z ≥ (2 : ℝ), χ z = 0) :
    ∃ K : Set M, IsCompact K ∧ ∀ s ≤ b,
      Function.support (regularitySpatialCutoff hn Q χ R s) ⊆ K := by
  let θ := 1-b/Q
  have ht := (div_lt_one hQ).mpr hb
  have hθ : 0 < θ := sub_pos.mpr ht
  let D := canonicalPoleDiffeomorph hn (b/Q)
  let K := (f : M → ℝ) ⁻¹' Icc 0 (2*R/θ)
  have hK := (normalizedGradientRicciSoliton_potential_isProperMap hn).isCompact_preimage
    (isCompact_Icc (a := (0:ℝ)) (b := 2*R/θ))
  refine ⟨D ⁻¹' K,D.toHomeomorph.isCompact_preimage.mpr hK,?_⟩
  intro s hs y hy
  have huse : scalarCanonicalPotential hn (s/Q) y < 2*R := by
    by_contra! hh
    apply hy
    exact hχ _ ((le_div_iff₀ hR).mpr hh)
  have hle := div_le_div_of_nonneg_right hs hQ.le
  have hmono := scalarCanonicalPotential_antitone hn y (hle.trans_lt ht) ht hle
  change θ*f (D y) ≤ _ at hmono
  exact ⟨normalizedGradientRicciSoliton_potential_nonneg hn _,(le_div_iff₀ hθ).mpr
    (by linarith [hmono.trans huse.le,mul_comm θ (f (D y))])⟩

/-- Above the potential level, the cutoff is one in both time and spatial germs.
This applies to arbitrary closed-band within derivatives, including their endpoints. -/
theorem regularitySpatialCutoff_native_error_eq_of_level
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q R s : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hs : s < Q)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (h1 : ∀ z ≤ (1 : ℝ), χ z = 1)
    (Y : ℝ → M → ℝ) (y : M) (J : Set ℝ) (hY : ContMDiff I 𝓘(ℝ) ∞ (Y s))
    (hlevel : scalarCanonicalPotential hn (s / Q) y < R) :
    let G := localSignScaledMetric hn Q hQ s
    let v := regularitySpatialCutoff hn Q χ R
    |derivWithin (fun r => Y r y*v r y) J s-
      laplacian (LeviCivita G) G (fun z => Y s z*v s z) y|+
      |normGradSqFun G (fun z => Y s z*v s z) y-1| =
      |derivWithin (fun r => Y r y) J s-laplacian (LeviCivita G) G (Y s) y|+
        |normGradSqFun G (Y s) y-1| := by
  intro G v
  have hval : scalarCanonicalPotential hn (s/Q) y/R < 1 := (div_lt_one hR).mpr hlevel
  have hF := scalarCanonicalPotential_smooth hn (s/Q)
  have hsp : (v s : M → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [((hF.continuous.continuousAt).div_const R).eventually
      (gt_mem_nhds hval)] with z hz
    exact h1 _ hz.le
  have ht : (fun r => v r y) =ᶠ[𝓝 s] fun _ => 1 := by
    have hct := (scaledPotential_forced_heat hn hdim hQ hs y).continuousAt.div_const R
    filter_upwards [hct.eventually (gt_mem_nhds hval)] with r hr
    exact h1 _ hr.le
  have hprod : (fun z => Y s z*v s z) =ᶠ[𝓝 y] Y s := hsp.mono fun z hz => by
    change v s z = 1 at hz
    change Y s z*v s z = Y s z
    rw [hz,mul_one]
  have htprod : (fun r => Y r y*v r y) =ᶠ[𝓝 s] fun r => Y r y :=
    ht.mono fun r hr => by
      change v r y = 1 at hr
      change Y r y*v r y = Y r y
      rw [hr,mul_one]
  have hv : ContMDiff I 𝓘(ℝ) ∞ (v s) := hχ.contMDiff.comp (hF.div_const R)
  have hlap : laplacian (LeviCivita G) G (fun z => Y s z*v s z) y =
      laplacian (LeviCivita G) G (Y s) y :=
    laplacian_congr_of_eventuallyEq (LeviCivita G) G
    (hY.mul hv).contMDiffAt hY.contMDiffAt hprod
  have hgrad : gradFun G (fun z => Y s z*v s z) y = gradFun G (Y s) y := by
    have hd := hprod.mfderiv_eq (I := I) (I' := 𝓘(ℝ))
    unfold gradFun metricSharp
    rw [hd, hprod.eq_of_nhds]
    rfl
  rw [htprod.derivWithin_eq_of_nhds,hlap]
  simp only [normGradSqFun,hgrad]

/-- The actual native heat-plus-unit-Gram error is eventually exactly the uncut
error at every point. This is the pointwise input for finite-spacetime DCT. -/
theorem regularitySpatialCutoff_native_error_eventually_eq
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ z ≤ (1 : ℝ), χ z = 1) (Y : ℝ → M → ℝ) (y : M) (J : Set ℝ)
    (hY : ContMDiff I 𝓘(ℝ) ∞ (Y s)) :
    let G := localSignScaledMetric hn Q hQ s
    (fun R : ℝ =>
      |derivWithin (fun r => Y r y*regularitySpatialCutoff hn Q χ R r y) J s-
        laplacian (LeviCivita G) G (fun z => Y s z*regularitySpatialCutoff hn Q χ R s z) y|+
        |normGradSqFun G (fun z => Y s z*regularitySpatialCutoff hn Q χ R s z) y-1|)
      =ᶠ[atTop] fun _ =>
      |derivWithin (fun r => Y r y) J s-laplacian (LeviCivita G) G (Y s) y|+
        |normGradSqFun G (Y s) y-1| := by
  intro G
  filter_upwards [eventually_gt_atTop (max 0 (scalarCanonicalPotential hn (s/Q) y))] with R hR
  exact regularitySpatialCutoff_native_error_eq_of_level hn hdim hQ
    ((le_max_left _ _).trans_lt hR) hs hχ h1 Y y J hY ((le_max_right _ _).trans_lt hR)

/-- The manuscript's literal canonical coordinate is jointly smooth on the
strict-past open slab, directly from the complete soliton flow. -/
theorem scalarCanonicalCoordinate_joint_smooth
    (hn : normalizedGradientRicciSoliton g f) (x : M) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (scalarCanonicalCoordinate hn x)) (Iio 1 ×ˢ (univ : Set M)) := by
  intro p hp
  have hF := scalarCanonicalPotential_joint_smoothAt hn hp.1 p.2
  have hC : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => (scalarCanonicalPotential hn z.1 z.2+2*z.1-f x) /
        Real.sqrt (f x)) p :=
    ((hF.add (contMDiffAt_const.mul contMDiffAt_fst)).sub
      contMDiffAt_const).div_const (Real.sqrt (f x))
  exact hC.contMDiffWithinAt

/-- The true spatially and temporally rescaled native scalar coordinate has
joint smoothness on every strict-past model slab. -/
theorem rescaled_scalarCanonicalCoordinate_joint_smooth
    (hn : normalizedGradientRicciSoliton g f) (x : M) {Q : ℝ} (hQ : 0 < Q) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => Real.sqrt Q*scalarCanonicalCoordinate hn x (p.1/Q) p.2)
      (Iio Q ×ˢ (univ : Set M)) := by
  intro p hp
  have ht := (div_lt_one hQ).mpr (show p.1 < Q from hp.1)
  have hF : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => scalarCanonicalPotential hn (z.1/Q) z.2) p :=
    (scalarCanonicalPotential_joint_smoothAt hn ht p.2).comp p
      ((contMDiffAt_fst.div_const Q).prodMk contMDiffAt_snd)
  have hC : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => Real.sqrt Q*((scalarCanonicalPotential hn (z.1/Q) z.2+
        2*(z.1/Q)-f x)/Real.sqrt (f x))) p :=
    contMDiffAt_const.mul (((hF.add (contMDiffAt_const.mul
      (contMDiffAt_fst.div_const Q))).sub contMDiffAt_const).div_const (Real.sqrt (f x)))
  exact hC.contMDiffWithinAt

/-- For the manuscript coordinate, the bounded value truncation followed by
the genuine spatial cutoff is an actual jointly smooth test on the model slab.
This does not replace or strengthen any arbitrary-coordinate regularity contract. -/
theorem regularitySpatialCutoff_truncated_scalarCoordinate_joint_smooth
    (hn : normalizedGradientRicciSoliton g f) (x : M) {Q : ℝ} (hQ : 0 < Q)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R m : ℝ) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => regularityValueTruncation m
        (Real.sqrt Q*scalarCanonicalCoordinate hn x (p.1/Q) p.2)*
          regularitySpatialCutoff hn Q χ R p.1 p.2) (Iio Q ×ˢ (univ : Set M)) :=
  ((regularityValueTruncation_contDiff m).contMDiff.comp_contMDiffOn
    (rescaled_scalarCanonicalCoordinate_joint_smooth hn x hQ)).mul
      (regularitySpatialCutoff_joint_smooth hn hQ hχ R)

/-- The same actual compact set contains a cutoff product with any coordinate;
no second moment, smoothness or boundedness of that coordinate is needed for support. -/
theorem regularitySpatialCutoff_mul_uniform_support [NeZero (Module.finrank ℝ E)]
    (hn : normalizedGradientRicciSoliton g f) {Q b R : ℝ} (hQ : 0 < Q) (hb : b < Q)
    (hR : 0 < R) {χ : ℝ → ℝ} (hχ : ∀ z ≥ (2 : ℝ), χ z = 0) (Y : ℝ → M → ℝ) :
    ∃ K : Set M, IsCompact K ∧ ∀ s ≤ b, ∀ y ∉ K,
      Y s y*regularitySpatialCutoff hn Q χ R s y = 0 := by
  obtain ⟨K,hK,hsupport⟩ := regularitySpatialCutoff_uniform_support hn hQ hb hR hχ
  refine ⟨K,hK,?_⟩
  intro s hs y hy
  have hz : regularitySpatialCutoff hn Q χ R s y = 0 := by
    by_contra hh
    exact hy (hsupport s hs hh)
  rw [hz,mul_zero]

end RicciFlow.VolumeDichotomy

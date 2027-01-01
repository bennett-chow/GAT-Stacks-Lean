/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Measure.ChartVolume
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscEndMass

/-! # Full volume of a dense holomorphic open -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- A dense union of principal holomorphic opens has full volume
for each smooth metric on the prescribed ambient open. -/
def nativeDiscOpenFullContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] (Ω : TopologicalSpace.Opens Y) [SigmaCompactSpace Ω]
    (W : TopologicalSpace.Opens Ω),
    let S := Set.range fun x : W => (x.val : Y)
    Dense S →
    (∀ p : Y, ∃ (c : OpenPartialHomeomorph Y F) (U : Set F),
      c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y ∧
      p ∈ c.source ∧ IsOpen U ∧ U ⊆ c.target ∧ c p ∈ U ∧
      ∀ z ∈ U, c.symm z ∈ S → ∃ f : F → ℂ, f z ≠ 0 ∧
        ∀ w ∈ U, DifferentiableAt ℂ f w ∧ (f w ≠ 0 → c.symm w ∈ S)) →
    letI : MeasurableSpace Ω := borel Ω
    letI : BorelSpace Ω := ⟨rfl⟩
    ∀ g : SmoothRiemannianMetric 𝓘(ℝ, F) Ω,
      ∀ᵐ y ∂riemannianVolumeMeasure 𝓘(ℝ, F) Ω g, y ∈ W

open Metric

private lemma zero_volume {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [Measure.IsAddHaarMeasure μ]
    {U B : Set F} (ho : IsOpen U) (hc : Convex ℝ U) (hm : MeasurableSet B)
    {x : F} (hx : x ∈ U) {f : F → ℂ} (hn : f x ≠ 0)
    (hf : ∀ y ∈ U, DifferentiableAt ℂ f y) (hb : ∀ y ∈ B, y ∈ U ∧ f y = 0) :
    μ B = 0 := by
  have hline (v : F) : ∀ᵐ t ∂(volume : Measure ℂ), t • v + x ∉ B := by
    let L := fun t : ℂ => t • v + x
    have hl : Differentiable ℂ L := by unfold L; fun_prop
    let D := L ⁻¹' U
    have hd : IsOpen D := ho.preimage hl.continuous
    have hp : Convex ℝ D := by
      intro a ha b hb' r s hr hs hrs
      change L (r • a + s • b) ∈ U
      have he : L (r • a + s • b) = r • L a + s • L b := by
        simp only [L, add_smul, smul_assoc, smul_add]
        rw [add_add_add_comm, ← add_smul, hrs, one_smul]
      rw [he]
      exact hc (show L a ∈ U from ha) (show L b ∈ U from hb') hr hs hrs
    have hg : DifferentiableOn ℂ (f ∘ L) D :=
      fun z hz => ((hf _ hz).comp z (hl z)).differentiableWithinAt
    have h0 : (0 : ℂ) ∈ D := by simpa [D, L]
    have he := ((hg.analyticOnNhd hd).eqOn_zero_or_eventually_ne_zero_of_preconnected
      hp.isPreconnected).resolve_left fun h => hn (by simpa [L] using h h0)
    have he' : {t | (f ∘ L) t = 0}ᶜ ∈ codiscreteWithin D := he
    have hc' := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (isDiscrete_of_codiscreteWithin he')
    have hnull := measure_eq_zero_iff_ae_notMem.mp (hc'.measure_zero volume)
    filter_upwards [hnull] with t ht
    intro h
    exact ht ⟨(hb _ h).2, (hb _ h).1⟩
  have hm' : MeasurableSet {p : F × ℂ | p.2 • p.1 + x ∉ B} :=
    ((continuous_snd.smul continuous_fst).add continuous_const).measurable hm.compl
  have ht : ∀ᵐ t ∂(volume : Measure ℂ), ∀ᵐ v ∂μ, t • v + x ∉ B :=
    (Measure.ae_ae_comm hm').mp (ae_of_all _ hline)
  have hnz : ∀ᵐ t ∂(volume : Measure ℂ), t ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
  obtain ⟨t, ht', ht₀⟩ := (ht.and hnz).exists
  let T : F →ₗ[ℝ] F := t • LinearMap.id
  have hs : Function.Surjective T :=
    fun y => ⟨t⁻¹ • y, smul_inv_smul₀ ht₀ y⟩
  let Z := (fun y => y + x) ⁻¹' B
  have hzero : μ (T ⁻¹' Z) = 0 := measure_eq_zero_iff_ae_notMem.mpr ht'
  have hmz : μ Z = 0 := by
    have h := Measure.addHaar_image_linearMap μ T (T ⁻¹' Z)
    rwa [hs.image_preimage, hzero, mul_zero] at h
  exact (measure_preimage_add_right μ x B).symm.trans hmz

private lemma cover_null {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [Measure.IsAddHaarMeasure μ] (D B : Set F) (hm : MeasurableSet B)
    (hb : B ⊆ D)
    (hw : ∀ z ∈ D, ∃ (r : ℝ) (x : F) (f : F → ℂ), 0 < r ∧ x ∈ ball z r ∧ f x ≠ 0 ∧
      ∀ y ∈ ball z r, DifferentiableAt ℂ f y ∧ (y ∈ B → f y = 0)) : μ B = 0 := by
  choose r x f hr hx hn hf using fun z : D => hw z z.property
  let U := fun z : D => ball (z : F) (r z)
  have hcover : D ⊆ ⋃ z : D, U z := fun z hz =>
    mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr _)⟩
  obtain ⟨s, hs, hsub⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover
    U (fun _ => isOpen_ball) hcover
  have hle : B ⊆ ⋃ z ∈ s, B ∩ U z := by
    intro y hy
    obtain ⟨z, hz, hy'⟩ := mem_iUnion₂.mp (hsub (hb hy))
    exact mem_iUnion₂.mpr ⟨z, hz, hy, hy'⟩
  apply measure_mono_null hle
  refine (measure_biUnion_null_iff hs).mpr ?_
  intro z _
  exact zero_volume μ isOpen_ball (convex_ball _ _) (hm.inter measurableSet_ball)
    (hx z) (hn z) (fun y hy => (hf z y hy).1) fun y hy => ⟨hy.2, (hf z y hy.2).2 hy.1⟩

/-- Work on the actual open subtype charts. Holomorphic transition
to the given coordinates precedes the choice of a witness on each ball. -/
theorem native_disc_open_full : nativeDiscOpenFullContract := by
  intro F _ _ _ Y _ _ _ _ Ω _ W S hd h g
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : MeasurableSpace Ω := borel Ω
  let : BorelSpace Ω := ⟨rfl⟩
  change riemannianVolumeMeasure 𝓘(ℝ, F) Ω g (W : Set Ω)ᶜ = 0
  apply Geometry.Measure.riemannianVolumeMeasure_eq_zero_of_chart_preimages g
    W.isOpen.measurableSet.compl
  intro a
  let q := chartAt F a
  have htarget : (extChartAt 𝓘(ℝ, F) a).target = q.target := by
    rw [extChartAt_target]
    change id ⁻¹' q.target ∩ range id = q.target
    simp
  rw [htarget, extChartAt_coe_symm]
  let B := q.target \ (q.target ∩ q.symm ⁻¹' (W : Set Ω))
  have hm : MeasurableSet B := q.open_target.measurableSet.diff
    (q.isOpen_inter_preimage_symm W.isOpen).measurableSet
  refine measure_mono_null ?_ (cover_null modelHaar q.target B hm sdiff_subset ?_)
  · rintro z ⟨hz, ht⟩
    exact ⟨ht, fun h' => hz h'.2⟩
  intro z hz
  let i : Ω → Y := Subtype.val
  let p := i (q.symm z)
  obtain ⟨c, U, hcat, hp, hu, _, hc, hf⟩ := h p
  let G := i ∘ q.symm
  let H := c ∘ G
  have hg : ContinuousAt G z := continuous_subtype_val.continuousAt.comp (q.continuousAt_symm hz)
  have hn : ∀ᶠ w in 𝓝 z, w ∈ q.target ∧ G w ∈ c.source ∧ H w ∈ U := by
    filter_upwards [q.open_target.mem_nhds hz, hg (c.open_source.mem_nhds hp),
      ((c.continuousAt hp).comp hg) (hu.mem_nhds hc)] with w hw hw' hw''
    exact ⟨hw, hw', hw''⟩
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp hn
  have hball : IsOpen (G '' ball z r) := by
    rw [show G = i ∘ q.symm from rfl, Set.image_comp]
    exact Ω.isOpen.isOpenMap_subtype_val _ (q.symm.isOpen_image_of_subset_source isOpen_ball
      (fun w hw => (hs hw).1))
  obtain ⟨_, hmem, x, hx, rfl⟩ := ((mem_closure_iff_frequently.mp (hd p)).and_eventually
    (hball.mem_nhds (show p ∈ G '' ball z r from ⟨z, mem_ball_self hr, rfl⟩))).exists
  have he (w) (hw : w ∈ ball z r) : c.symm (H w) = G w := c.left_inv (hs hw).2.1
  obtain ⟨f, hfx, hf'⟩ := hf (H x) (hs hx).2.2 (by rwa [he x hx])
  refine ⟨r, x, f ∘ H, hr, hx, hfx, ?_⟩
  intro y hy
  obtain ⟨ht, hsrc, hy'⟩ := hs hy
  have hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ i := contMDiff_subtype_val
  have hq := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ∞) a
  have ht' : DifferentiableAt ℂ H y := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    exact ((contMDiffAt_of_mem_maximalAtlas hcat hsrc).mdifferentiableAt (by simp)).comp y
      ((hi.mdifferentiable (by simp) _).comp y
        ((contMDiffAt_symm_of_mem_maximalAtlas hq ht).mdifferentiableAt (by simp)))
  refine ⟨(hf' _ hy').1.comp y ht', ?_⟩
  intro hyB
  by_contra hne
  have hS := (hf' _ hy').2 hne
  rw [he y hy] at hS
  obtain ⟨w, hw⟩ := hS
  have hw' : w.val = q.symm y := Subtype.ext hw
  apply hyB.2
  refine ⟨ht, ?_⟩
  change q.symm y ∈ W
  rw [← hw']
  exact w.property

end DifferentialGeometry.PDE.RicciFlow
end

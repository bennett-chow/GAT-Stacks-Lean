/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.ChartLipschitz.DistanceComparison
import DifferentialGeometry.Geometry.Metric.CurveVariation.Restriction
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscEndTests

/-! # Local distance comparison across a holomorphic deletion -/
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

/-- In preferred charts assume local principal neighborhoods of the
retained points. The loss can be arbitrarily close to one even in a
neighborhood of a deleted center. -/
def nativeDiscOpenLocalContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [SigmaCompactSpace Y] (W : TopologicalSpace.Opens Y),
    (∀ p : Y, let c := chartAt F p
      ∃ U ∈ 𝓝 (c p), ∀ z ∈ U, c.symm z ∈ W → ∃ f : F → ℂ, f z ≠ 0 ∧
        ∀ w ∈ U, DifferentiableAt ℂ f w ∧ (f w ≠ 0 → c.symm w ∈ W)) →
    ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (K : ℝ) (_ : 1 < K) (p : Y),
      ∃ V ∈ 𝓝 p, ∀ x y : W, (x : Y) ∈ V → (y : Y) ∈ V →
        riemannianEDistOf (g.restrictOpen W) x y ≤
          ENNReal.ofReal K * (ENNReal.ofReal K * riemannianEDistOf g x y)

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped NNReal

private lemma disc_shift_clear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set F} (ho : IsOpen U) (hc : Convex ℝ U) {x y : F} (hx : x ∈ U) (hy : y ∈ U)
    {f : F → ℂ} (hn : f x ≠ 0) (hf : ∀ z ∈ U, DifferentiableAt ℂ f z) :
    ∀ᶠ a : ℝ in 𝓝[≠] 0, ∀ t ∈ Icc (0 : ℝ) 1,
      let w := ((t : ℂ) + a * Complex.I) • (y - x) + x
      w ∈ U ∧ f w ≠ 0 := by
  let L := fun t : ℂ => t • (y - x) + x
  have hl : Differentiable ℂ L := by unfold L; fun_prop
  let D := L ⁻¹' U
  have hd : IsOpen D := ho.preimage hl.continuous
  have hp : Convex ℝ D := by
    intro a ha b hb r s hr hs hrs
    change L (r • a + s • b) ∈ U
    have he : L (r • a + s • b) = r • L a + s • L b := by
      simp only [L, add_smul, smul_assoc, smul_add]
      rw [add_add_add_comm, ← add_smul, hrs, one_smul]
    rw [he]
    exact hc (show L a ∈ U from ha) (show L b ∈ U from hb) hr hs hrs
  have hg : DifferentiableOn ℂ (f ∘ L) D :=
    fun z hz => ((hf _ hz).comp z (hl z)).differentiableWithinAt
  have h₀ : (0 : ℂ) ∈ D := by simpa [D, L] using hx
  have h₁ : (1 : ℂ) ∈ D := by simpa [D, L] using hy
  let A := fun z : ℝ × ℝ => (z.2 : ℂ) + z.1 * Complex.I
  have hA : Continuous A := by unfold A; fun_prop
  have he : ∀ᶠ a : ℝ in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1,
      a ≠ 0 → A (a, t) ∈ D ∧ (f ∘ L) (A (a, t)) ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have ht' : (t : ℂ) ∈ D := by
      simpa using hp h₀ h₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have ht'' : ∀ᶠ z in 𝓝[≠] (t : ℂ), (f ∘ L) z ≠ 0 := by
      by_contra! h
      have hz := (hg.analyticOnNhd hd).eqOn_zero_of_preconnected_of_frequently_eq_zero
        hp.isPreconnected ht' h h₀
      exact hn (by simpa [L] using hz)
    have hlim : Tendsto A (𝓝 (0, t)) (𝓝 (t : ℂ)) := by
      simpa [A] using hA.continuousAt (x := (0, t)) |>.tendsto
    filter_upwards [hlim.eventually (hd.eventually_mem ht'),
      hlim.eventually (eventually_nhdsWithin_iff.mp ht'')] with z hz hz' ha
    refine ⟨hz, hz' ?_⟩
    exact fun h => ha (by simpa [A] using congrArg Complex.im h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with a ha ha' t ht
  exact ha t ht ha'

private lemma disc_shift_speed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (A : F →L[ℝ] H)
    (x y : F) (a s t : ℝ) :
    let L := fun r : ℝ => ((r : ℂ) + a * Complex.I) • (y - x) + x
    edist (A (L s)) (A (L t)) = edist (A x) (A y) * edist s t := by
  intro L
  have he : L s - L t = (s - t) • (y - x) := by
    simp only [L, add_sub_add_right_eq_sub, ← sub_smul, ← Complex.ofReal_sub,
      Complex.coe_smul]
  rw [edist_dist, edist_dist (A x), edist_dist s, dist_eq_norm, ← map_sub, he,
    map_smul, norm_smul, map_sub, norm_sub_rev (A y), ← dist_eq_norm, ← dist_eq_norm,
    ENNReal.ofReal_mul dist_nonneg, mul_comm]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace in
private lemma disc_shift_limit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
    (W : TopologicalSpace.Opens Y) (g : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (x y : W) (B : ℝ≥0) (γ : ℝ → ℝ → Y)
    (h₀ : Tendsto (fun a => γ a 0) (𝓝[≠] 0) (𝓝 (x : Y)))
    (h₁ : Tendsto (fun a => γ a 1) (𝓝[≠] 0) (𝓝 (y : Y)))
    (h : ∀ᶠ a in 𝓝[≠] (0 : ℝ), (∀ t ∈ Icc (0 : ℝ) 1, γ a t ∈ W) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        riemannianEDistOf g (γ a s) (γ a t) ≤ B * edist s t) :
    riemannianEDistOf (g.restrictOpen W) x y ≤ B := by
  classical
  let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let g' := g.restrictOpen W
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, F) : W → Type _) := ⟨g'.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle F (TangentSpace 𝓘(ℝ, F) : W → Type _) :=
    ⟨g'.inner, g'.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace W := .ofRiemannianMetric 𝓘(ℝ, F) W
  let R := fun z : Y => if hz : z ∈ W then (⟨z, hz⟩ : W) else x
  have hr (z : W) : Tendsto R (𝓝 (z : Y)) (𝓝 z) := by
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    apply tendsto_id.congr'
    filter_upwards [W.isOpen.mem_nhds z.property] with u hu
    change u = (R u : Y)
    unfold R
    split
    · rfl
    · contradiction
  apply le_of_tendsto ((hr x |>.comp h₀).edist (hr y |>.comp h₁))
  filter_upwards [h] with a ha
  have he (t) (ht : t ∈ Icc (0 : ℝ) 1) : (R (γ a t) : Y) = γ a t := by
    unfold R
    rw [dite_eq_left (ha.1 _ ht)]
  have hl := riemannianEDistOf_restrictOpen_le_of_lipschitz g W
    (s := Icc (0 : ℝ) 1) ordConnected_Icc (γ := fun t => R (γ a t)) (C := B)
    (by
      intro s t
      rw [he _ s.property, he _ t.property]
      exact ha.2 s s.property t t.property)
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ ⟨1, right_mem_Icc.mpr zero_le_one⟩
  change riemannianEDistOf g' (R (γ a 0)) (R (γ a 1)) ≤ B * edist (0 : ℝ) 1 at hl
  rw [edist_dist, dist_zero_left, norm_one, ENNReal.ofReal_one, mul_one] at hl
  exact hl

/-- Translate the entire segment in one complex line. The two endpoints
converge inside the open. The metric cost is unchanged in the frozen norm. -/
theorem native_disc_open_local : nativeDiscOpenLocalContract := by
  intro F _ _ _ Y _ _ _ _ _ W h g K hK p
  let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let c := chartAt F p
  let A := metricChartEuclideanEquiv g p
  obtain ⟨V, hv, hsub, hcmp⟩ := exists_open_riemannianEDistOf_comparison g p hK
  have hdist (x : Y) (hx : x ∈ V) (y : Y) (hy : y ∈ V) :
      edist (A (c x)) (A (c y)) ≤ ENNReal.ofReal K * riemannianEDistOf g x y ∧
      riemannianEDistOf g x y ≤ ENNReal.ofReal K * edist (A (c x)) (A (c y)) := by
    have he := edist_metricChartEuclideanEquiv g p x y
    change edist (A (c x)) (A (c y)) = _ at he
    rw [he]
    exact hcmp x hx y hy
  obtain ⟨U, hu, hgood⟩ := h p
  have hp : p ∈ c.source := hsub hv
  have ht : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    simpa only [c.left_inv hp] using (c.continuousAt_symm (c.map_source hp)).tendsto
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hu
    (inter_mem (c.open_target.mem_nhds (c.map_source hp)) (ht (V.isOpen.mem_nhds hv))))
  let B := Metric.ball (c p) r
  refine ⟨(V : Set Y) ∩ c ⁻¹' B, inter_mem (V.isOpen.mem_nhds hv)
    ((c.continuousAt hp).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)), ?_⟩
  rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
  let u := c x
  let v := c y
  have hx₀ : c.symm u = (x : Y) := c.left_inv (hsub hx)
  obtain ⟨f, hf, hhol⟩ := hgood u (hb hx').1 (hx₀.symm ▸ x.property)
  have hsafe := disc_shift_clear Metric.isOpen_ball (convex_ball _ _) hx' hy' hf
    (fun z hz => (hhol z (hb hz).1).1)
  let L := fun a t : ℝ => ((t : ℂ) + a * Complex.I) • (v - u) + u
  let γ := fun a t => c.symm (L a t)
  have hc (t) : Continuous (fun a => L a t) := by unfold L; fun_prop
  have h₀ : Tendsto (fun a => γ a 0) (𝓝[≠] 0) (𝓝 (x : Y)) := by
    have h' : Tendsto (fun a => L a 0) (𝓝[≠] 0) (𝓝 u) := by
      simpa [L] using ((hc 0).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    have h'' := (c.continuousAt_symm (c.map_source (hsub hx))).tendsto.comp h'
    rw [c.left_inv (hsub hx)] at h''
    exact h''
  have h₁ : Tendsto (fun a => γ a 1) (𝓝[≠] 0) (𝓝 (y : Y)) := by
    have h' : Tendsto (fun a => L a 1) (𝓝[≠] 0) (𝓝 v) := by
      simpa [L] using ((hc 1).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    have h'' := (c.continuousAt_symm (c.map_source (hsub hy))).tendsto.comp h'
    rw [c.left_inv (hsub hy)] at h''
    exact h''
  let b := Real.toNNReal K * nndist (A u) (A v)
  have he : (b : ℝ≥0∞) = ENNReal.ofReal K * edist (A u) (A v) := by
    rw [edist_nndist, ENNReal.ofReal, ENNReal.coe_mul]
  refine le_trans (disc_shift_limit W g x y b γ h₀ h₁ ?_) ?_
  · filter_upwards [hsafe] with a ha
    refine ⟨fun t ht' => (hhol _ (hb (ha t ht').1).1).2 (ha t ht').2, ?_⟩
    intro s hs t ht'
    have hs' := (hb (ha s hs).1).2
    have ht'' := (hb (ha t ht').1).2
    refine (hdist _ hs'.2 _ ht''.2).2.trans ?_
    rw [c.right_inv hs'.1, c.right_inv ht''.1, he, mul_assoc]
    exact le_of_eq (congrArg (ENNReal.ofReal K * ·) (disc_shift_speed A.toContinuousLinearMap
      u v a s t))
  · rw [he]
    exact mul_le_mul_right (hdist _ hx _ hy).1 _

end DifferentialGeometry.PDE.RicciFlow
end

/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import OpenUpperInputs
import TranslatedLine

/-! # The local cap and the cost of the actual translated competitors -/

noncomputable section
open Set Filter Manifold Bundle MeasureTheory Metric ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ContDiff Manifold

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G]

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮II, G; ℝ⟯

omit [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G] in
/-- Bound the chart coefficients on the same compact set before
choosing any velocity or a translated segment. -/
theorem open_speed_cap {g : ℝ → SmoothRiemannianMetric II G}
    {h : SmoothRiemannianMetric II G} {A χ : DifferentialForm II G 2} {φ : ℝ → Sc}
    (tr : OpenScalarTrace g h A χ φ) (x : G) {K : Set E}
    (hc : IsCompact K) (hs : K ⊆ (chartAt E x).target) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u ∈ K, ∀ v : E,
      initialChartMetric (g t) x v u ≤ (L * ‖v‖) ^ 2 := by
  let c := chartAt E x
  have ha := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
  have hcont := (native_disc_pullback_metric h _ ha).2.1.continuousOn
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn (hcont.mono hs)
  obtain ⟨B, hB, cap⟩ := tr.2.2 _ (hc.image_of_continuousOn (c.continuousOn_symm.mono hs))
  let L := Real.sqrt (B * (|D| + 1))
  refine ⟨L, by unfold L; positivity, ?_⟩
  filter_upwards [cap] with t ht
  intro u hu v
  let P := pullbackMetricCoefficients h c.symm u
  have bound : P v v ≤ (|D| + 1) * ‖v‖ * ‖v‖ := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply (P v).le_opNorm v |>.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
    exact (P.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((hD u hu).trans (by linarith [le_abs_self D])) (norm_nonneg v))
  change initialChartMetric (g t) x v u ≤ (L * ‖v‖) ^ 2
  have hl : L ^ 2 = B * (|D| + 1) := Real.sq_sqrt (by positivity)
  rw [mul_pow, hl]
  refine (ht (c.symm u) (mem_image_of_mem _ hu) (mfderiv II II c.symm u v)).trans ?_
  exact (mul_le_mul_of_nonneg_left bound hB.le).trans_eq (by ring)

omit [SigmaCompactSpace G] in
/-- Compute the segment length in the regular metric, allowing the
actual outgoing distance to be smaller. -/
theorem open_segment_cost (g : SmoothRiemannianMetric II G) {Z : Type} [MetricSpace Z]
    (a : G → Z) (ha : ∀ x y, dist (a x) (a y) ≤ (riemannianEDistOf g x y).toReal)
    (x : G) {R : ℝ}
    (hs : ∀ u ∈ ball (0 : E) R, u + chartAt E x x ∈ (chartAt E x).target) :
    let c := chartAt E x
    let j := fun u => c.symm (u + c x)
    ∀ p ∈ ball (0 : E) R, ∀ q ∈ ball (0 : E) R, dist (a (j p)) (a (j q)) ≤
      ∫ s in Icc (0 : ℝ) 1, √(initialChartMetric g x (q - p) ((1 - s) • p + s • q + c x)) := by
  intro c j
  let : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace G := g.toPseudoMetricSpace
  let b := fun y : G => (y : UniformSpace.Completion G)
  have hb (y z : G) : riemannianEDistOf g y z = edist (b y) (b z) := by
    rw [show edist (b y) (b z) = edist y z from UniformSpace.Completion.edist_eq y z,
      g.toPseudoMetricSpace_edist]
  let f := fun u : E => u + c x
  have hf : ContMDiff II II 1 f := contMDiff_iff_contDiff.mpr (by unfold f; fun_prop)
  have hc := ComplexManifold.maximalAtlas_real
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x)
  have hj : ContMDiffOn II II 1 j (ball 0 R) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hc).of_le (by decide)).comp hf.contMDiffOn hs
  have pull (u) (hu : u ∈ ball (0 : E) R) (v : E) :
      initialChartMetric g x v (u + c x) =
        g.inner (j u) (mfderiv II II j u v) (mfderiv II II j u v) := by
    have hc' := (contMDiffAt_symm_of_mem_maximalAtlas hc (hs u hu)).mdifferentiableAt
      (by decide)
    have der : mfderiv II II f u v = v := by
      rw [mfderiv_eq_fderiv]
      simp [f, fderiv_add_const]
      rfl
    have same : mfderiv II II j u v = mfderiv II II c.symm (f u) v := by
      exact (mfderiv_comp_apply u hc' (hf.contMDiffAt.mdifferentiableAt one_ne_zero) v).trans
        (congrArg (mfderiv II II c.symm (f u)) der)
    rw [same]
    rfl
  intro p hp q hq
  have h := translated_line g b hb j hj (G := fun u v => initialChartMetric g x v (u + c x))
    pull p hp q hq
  rw [dist_edist, ← hb] at h
  exact (ha _ _).trans h

end MMPCheck.Projective
end

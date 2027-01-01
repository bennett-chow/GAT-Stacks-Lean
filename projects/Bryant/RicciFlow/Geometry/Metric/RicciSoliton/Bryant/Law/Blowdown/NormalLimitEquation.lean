/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.NormalJetLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.AxialLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.NormalClockLimit

/-! # Equation and axial derivative of the actual punctured-space limit

The finite-scale representatives are allowed to depend on time. We apply
the time derivative closure theorem to the raw tensor components; only the
right-hand side uses the Euclidean representatives.
-/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- A joint spatial jet limit at every pre-extinction log-polar point. -/
def PolarJointJets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℕ → ℝ → Cart → F) (b : ℝ → Cart → F) : Prop :=
  ∀ k : ℕ, ∀ p ∈ polarSpacetime, Tendsto (fun q : ℕ × (ℝ × Cart) =>
    iteratedFDeriv ℝ k (a q.1 q.2.1) q.2.2) (atTop ×ˢ 𝓝 p)
    (𝓝 (iteratedFDeriv ℝ k (b p.1) p.2))

theorem PolarJointJets.fixedSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℕ → ℝ → Cart → F} {b : ℝ → Cart → F} (h : PolarJointJets a b)
    {T : ℝ} {Y : Cart} (hp : (T, Y) ∈ polarSpacetime) (k : ℕ) :
    Tendsto (fun q : ℕ × ℝ => iteratedFDeriv ℝ k (a q.1 q.2) Y) (atTop ×ˢ 𝓝 T)
      (𝓝 (iteratedFDeriv ℝ k (b T) Y)) :=
  (h k (T,Y) hp).comp (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds))

theorem polar_slice_smooth {U : ℝ → Cart → CartesianBilinear}
    (hs : ∀ t, ContDiffOn ℝ ∞ (U t) {x | (t,x) ∈ polarSpacetime})
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ContDiffOn ℝ ∞ (U t) (puncturedBlowdown : Set Cart) :=
  (hs t).mono fun _ hx => ⟨ht,hx⟩

set_option backward.isDefEq.respectTransparency false in
theorem normalLimit_equation_axis [SigmaCompactSpace M] (C : NormalEndChart g f)
    (hs : gradientRicciSoliton g (-f) 0) {R m : ℕ → ℝ} {A : ℕ → Two} (hr : Tendsto R atTop atTop)
    (hA : ∀ i, SteadyStabilityEquation g (-f) (A i)) {U : ℝ → Cart → CartesianBilinear}
    (hsU : ∀ t, ContDiffOn ℝ ∞ (U t) {x | (t,x) ∈ polarSpacetime})
    (hg : PolarJointJets (fun n => polarGramModel C (R n)) polarCylinderMetricForm)
    (hj : PolarJointJets (fun n t => normalMovingForm C (R n) (m n) t (A n)) U)
    (hv : ∀ p ∈ polarSpacetime, Tendsto (fun q : ℕ × (ℝ × Cart) => normalMovingForm C
      (R q.1) (m q.1) q.2.1 (A q.1) q.2.2) (atTop ×ˢ 𝓝 p) (𝓝 (U p.1 p.2)))
    {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) (Y : puncturedBlowdown) (u v : Cart) :
    let G := puncturedShrinkingMetric T hT.2
    let B := puncturedTensorAt U T
    HasDerivAt (fun s => U s Y u v) (lichnerowiczValue G B Y u v) T ∧
      covStep G 2 B Y (Fin.cons (Y : Cart) (vec2 (I := I₄) u v)) = 0 := by
  have hsu := polar_slice_smooth hsU hT
  have hY : (Y : Cart) ≠ 0 := Y.property
  have hp : (T,(Y : Cart)) ∈ polarSpacetime := ⟨hT,hY⟩
  let G := puncturedShrinkingMetric T hT.2
  let B := puncturedTensor (U T) hsu
  obtain ⟨Q⟩ := nonempty_puncturedGerm G B (isCompact_singleton (x := (Y : Cart)))
    (singleton_subset_iff.mpr Y.property)
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 T
  let D (q : ℕ × ℝ) := normalEuclideanData C (R q.1) (m q.1) q.2 (A q.1) Y
  have hR := hr.comp (tendsto_fst (f := atTop) (g := 𝓝 T))
  have hvalid := eventually_normalChart_valid C (L := L) hR tendsto_snd
    (tendsto_const_nhds (x := (Y : Cart))) hT.2 hY
  have hG : JetsConverge L (fun _ => (Y : Cart)) Y
      (fun i => euclideanGram (D i).1) (euclideanGram Q.metric) :=
    normalData_metricJets C hT.2 hvalid Q (hg.fixedSpace hp)
  have hB (z : Fin 2 → Cart) : JetsConverge L (fun _ => (Y : Cart)) Y
      (fun i y => (D i).2 y z) (fun y => Q.tensor y z) :=
    normalData_tensorJets C hT.2 hsu hvalid Q (hj.fixedSpace hp) z
  have hsp := spatialJetConvergence_of_euclidean hG hB
  have hsc := scalar_jetsConverge hG
  have hscalar := hsc.value
  have hm (w : Cart) : Tendsto (fun i => mvfderiv I₄ (metricScalarAt (D i).1) Y w) L
      (𝓝 (mvfderiv I₄ (metricScalarAt Q.metric) Y w)) := by
    simp only [mvfderiv_eq_fderiv]
    exact (hsc.fderiv.clm (ContinuousLinearMap.apply ℝ ℝ w)).value
  have he := hsp.normalClockRhs hR (Y : Cart) u v hscalar hm
  have hy := Q.covers (mem_singleton (Y : Cart))
  have hP := Q.punctured_lichnerowicz hy u v
  rw [puncturedChart_apply hY] at hP
  have htime := time_derivative_limit atTop
    (fun i s => normalMovingForm C (R i) (m i) s (A i) Y u v)
    (fun i s => normalClockRhs (D (i,s)).1 (D (i,s)).2 (R i) Y (Y : Cart) u v)
    (fun s => U s Y u v) he
    (hvalid.mono fun q hi => normalEuclideanData_equation C hi hs (hA q.1) u v) (by
      filter_upwards [isOpen_Ioo.mem_nhds hT] with s hs
      have h : Tendsto (fun i => normalMovingForm C (R i) (m i) s (A i) Y) atTop (𝓝 (U s Y)) :=
        (hv (s,(Y : Cart)) ⟨hs,hY⟩).comp (tendsto_id.prodMk tendsto_const_nhds)
      exact ((ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ _ u)).continuous
        |>.continuousAt.tendsto.comp h)
  dsimp only
  rw [puncturedTensorAt_eq U hsu]
  refine ⟨hP ▸ htime,?_⟩
  let Z (q : ℕ × ℝ) := -(1 - metricScalarAt (D q).1 (Y : Cart) / R q.1) • (Y : Cart)
  have hZ : Tendsto Z L (𝓝 ((-1 : ℝ) • (Y : Cart))) := by
    have h₀ := hscalar.mul (tendsto_inv_atTop_zero.comp hR)
    simpa only [Z,div_eq_mul_inv,mul_zero,sub_zero,Function.comp_apply,Function.comp_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h₀).neg.smul (tendsto_const_nhds (x := (Y : Cart)))
  have hz := covStep_zero_of_rescaled_drift (Z := Z) hR hZ hsp u v
    (fun w => (modelCovComponent_jetsConverge hG hB 1 (Fin.cons w (vec2 (I := I₄) u v))).value)
    (hvalid.mono fun q hi => normalEuclideanData_axis C hi (hA q.1) u v)
  rw [← tensor0S_curry_apply_cons, map_smul] at hz
  change (-1 : ℝ) * _ = 0 at hz
  have hh := (mul_eq_zero.mp hz).resolve_left (by norm_num : (-1 : ℝ) ≠ 0)
  have hn := Q.punctured_iterCov hy 1
    (Fin.cons (Y : Cart) (vec2 (I := I₄) (x := (Y : Cart)) u v))
  rw [puncturedChart_apply hY] at hn
  exact hn.symm.trans hh

end BryantLaw

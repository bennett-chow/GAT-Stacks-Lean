/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.ParameterDerivative
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockSolution

/-! # Joint metric and speed from a single smooth potential -/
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
variable [T2Space M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- Joint regularity of the metric section and the prescribed
speed follows from the scalar family and the affine identity. -/
def nativeDiscClockJetsContract (A : Form E M 2) : Prop :=
  ∀ (χ : Form E M 2) (T : ℝ) (g : ℝ → SmoothRiemannianMetric II M)
    (f v : ℝ → C^∞⟮II, M; ℝ⟯),
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (Ioo 0 T ×ˢ univ) →
    (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => f r x) (v t x) t) →
    (∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (g t) ∧
      canonicalFundamentalForm (g t) = A + t • χ + manifoldDdc J (f t) (f t).contMDiff) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace II x →L[ℝ] TangentSpace II x →L[ℝ] ℝ)))
      (Ioo 0 T ×ˢ (univ : Set M)) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => v p.1 p.2) (Ioo 0 T ×ˢ univ)

local notation "TI" => ModelWithCorners.prod 𝓘(ℝ, ℝ) II
local notation "Sc" => C^∞⟮II, M; ℝ⟯
open FCapacityReferenceVolumeRicciProof

omit [FiniteDimensional ℂ E] in
private lemma clock_flat_square {U : Set E} {V : Set ℝ} (hU : IsOpen U)
    (f : ℝ → E → ℝ) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (V ×ˢ U)) (a : E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : ℝ × E => nativeDiscLevi (f p.1) p.2 a) (V ×ˢ U) := by
  have hd : ContDiffOn ℝ ∞ (Function.uncurry fun t => fderiv ℝ (f t)) (V ×ˢ U) :=
    hf.fderiv_snd hU (by simp)
  have hh := hd.fderiv_snd (m := ∞) hU (by simp)
  have H (b : E) := (hh.clm_apply (contDiffOn_const (c := b))).clm_apply
    (contDiffOn_const (c := b))
  rw [chartedSpaceSelf_prod, ← modelWithCornersSelf_prod, contMDiffOn_iff_contDiffOn]
  exact ((H a).add (H (Complex.I • a))).div_const 2

omit [T2Space M] [FiniteDimensional ℂ E] in
private lemma clock_form_square (A : Form E M 2) (p : M) (a : E) :
    ContMDiffOn II 𝓘(ℝ) ∞
      (fun y => let u := (trivializationAt E (TangentSpace II) p).symmL ℝ y a
        A y ![u, J y u]) (chartAt E p).source := by
  let e := trivializationAt E (TangentSpace II) p
  have hv : ContMDiffOn II (𝓘(ℝ, E).tangent) ∞
      (fun y => (⟨y, e.symmL ℝ y a⟩ : TangentBundle II M)) e.baseSet := by
    rw [e.contMDiffOn_iff (fun x hx => e.mem_source.mpr hx)]
    refine ⟨contMDiffOn_id, (contMDiffOn_const (c := a)).congr ?_⟩
    intro y hy
    rw [e.symmL_apply hy, e.apply_mk_symm hy]
  have h := ContMDiffOn.clm_bundle_apply₂ (E₁ := TangentSpace II) (E₂ := TangentSpace II)
    (E₃ := fun _ : M => ℝ) (b := id) (ψ := A.twistedBilinear J)
    (v := fun y => e.symmL ℝ y a) (w := fun y => e.symmL ℝ y a)
    (A.contMDiff_twistedBilinear J).contMDiffOn hv hv
  have h' : ContMDiffOn II 𝓘(ℝ) ∞
      (fun y => A.twistedBilinear J y (e.symmL ℝ y a) (e.symmL ℝ y a)) e.baseSet :=
    fun y hy => (contMDiffWithinAt_totalSpace.mp (h y hy)).2
  simp only [DifferentialForm.twistedBilinear_apply] at h'
  exact h'

omit [T2Space M] in
private lemma clock_moving_square (T : ℝ) (f : ℝ → Sc)
    (hf : ContMDiffOn TI 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2) (Ioo 0 T ×ˢ univ))
    (p : M) (a : E) :
    ContMDiffOn TI 𝓘(ℝ) ∞
      (fun q : ℝ × M => let u := (trivializationAt E (TangentSpace II) p).symmL ℝ q.2 a
        manifoldDdc J (f q.1) (f q.1).contMDiff q.2 ![u, J q.2 u])
      (Ioo 0 T ×ˢ (chartAt E p).source) := by
  let c := chartAt E p
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) p
  have hr := ComplexManifold.maximalAtlas_real hc
  have h₁ := contMDiffOn_of_mem_maximalAtlas hr
  have h₂ := contMDiffOn_symm_of_mem_maximalAtlas hr
  let F := fun t => ⇑(f t) ∘ c.symm
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo 0 T ×ˢ c.target) :=
    FCapacityPotentialTimeEvolution.contDiffOn_of_contMDiffOn_prod
      (hf.comp ((contMDiffOn_id (s := Ioo 0 T)).prodMap h₂) fun _ h => ⟨h.1, mem_univ _⟩)
  have hl := (clock_flat_square c.open_target F hF a).comp
    ((contMDiffOn_id (s := Ioo 0 T)).prodMap h₁) (fun _ h => ⟨h.1, c.map_source h.2⟩)
  apply hl.congr
  rintro ⟨t, y⟩ ⟨_, hy⟩
  have hd : c.MDifferentiable II II :=
    ⟨h₁.mdifferentiableOn (by simp), h₂.mdifferentiableOn (by simp)⟩
  have he := (native_disc_intrinsic_levi (f t) c.symm (c y) (F t)
    (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hy)) EventuallyEq.rfl).2 a
  let e := trivializationAt E (TangentSpace II) p
  have hu : mfderiv II II c.symm (c y) a = e.symmL ℝ y a := by
    have hu' := DFunLike.congr_fun (hd.symm_comp_deriv hy) (e.symmL ℝ y a)
    rw [ContinuousLinearMap.comp_apply, mfderiv_chartAt_symmL p hy] at hu'
    exact hu'
  rw [hu, c.left_inv hy] at he
  exact he.symm

omit [T2Space M] in
private lemma clock_joint_square (A χ : Form E M 2) (T : ℝ)
    (g : ℝ → SmoothRiemannianMetric II M) (f : ℝ → Sc)
    (hf : ContMDiffOn TI 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2) (Ioo 0 T ×ˢ univ))
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (g t) ∧
      canonicalFundamentalForm (g t) = A + t • χ + manifoldDdc J (f t) (f t).contMDiff)
    (p : M) (a : E) :
    ContMDiffOn TI 𝓘(ℝ) ∞
      (fun q : ℝ × M => let u := (trivializationAt E (TangentSpace II) p).symmL ℝ q.2 a
        (g q.1).inner q.2 u u) (Ioo 0 T ×ˢ (chartAt E p).source) := by
  have h (B : Form E M 2) := (clock_form_square B p a).comp
    (show ContMDiffOn TI II ∞ (@Prod.snd ℝ M) (Ioo 0 T ×ˢ (chartAt E p).source) from
      contMDiff_snd.contMDiffOn) (fun _ h => h.2)
  have h₁ : ContMDiffOn TI 𝓘(ℝ) ∞ (@Prod.fst ℝ M)
      (Ioo 0 T ×ˢ (chartAt E p).source) := contMDiff_fst.contMDiffOn
  apply ((h A |>.add (h₁.mul (h χ))).add (clock_moving_square T f hf p a)).congr
  rintro ⟨t, y⟩ ⟨ht, _⟩
  let u := (trivializationAt E (TangentSpace II) p).symmL ℝ y a
  change (g t).inner y u u = (A + t • χ + manifoldDdc J (f t) (f t).contMDiff) y ![u, J y u]
  rw [← (hg t ht).2, canonicalFundamentalForm_apply _ (hg t ht).1, (hg t ht).1]

omit [T2Space M] in
/-- Recover the metric coefficients by real polarization in a
single local frame. The time derivative uses the same potential. -/
theorem native_disc_clock_jets (A : Form E M 2) : nativeDiscClockJetsContract A := by
  intro χ T g f v hf hd hg
  constructor
  · apply metricCLMSection_jointContMDiffOn_of_local_coefficients
    intro p t ht
    let e := trivializationAt E (TangentSpace II) p
    let H := fun (q : ℝ × M) (a b : E) =>
      (g q.1).inner q.2 (e.symmL ℝ q.2 a) (e.symmL ℝ q.2 b)
    refine ⟨(chartAt E p).source, (chartAt E p).open_source, mem_chart_source E p,
      fun _ h => h, Ioo 0 T, isOpen_Ioo, ht, H, ?_, fun _ _ _ _ _ _ => rfl⟩
    intro a b
    have h := clock_joint_square A χ T g f hf hg p
    apply ((((h (a + b)).sub (h a)).sub (h b)).div_const 2).congr
    intro q _
    change H q a b = (H q (a + b) (a + b) - H q a a - H q b b) / 2
    simp only [H, map_add, _root_.add_apply]
    rw [(g q.1).symm q.2 (e.symmL ℝ q.2 b) (e.symmL ℝ q.2 a)]
    ring
  apply (DifferentialGeometry.Geometry.contMDiffOn_derivWithin_fst
    isOpen_Ioo.uniqueDiffOn hf).congr
  intro q hq
  exact ((hd q.1 hq.1 q.2).hasDerivWithinAt.derivWithin
    (isOpen_Ioo.uniqueDiffOn _ hq.1)).symm

end DifferentialGeometry.PDE.RicciFlow
end

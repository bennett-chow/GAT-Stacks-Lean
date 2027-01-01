import Continuation.SignatureScalarProduct.Scalar
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

/-! Local regularity of the original gradient, identified with the same metric's Riesz dual. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem gradient_eq_riesz (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    gradientFun g f x = Riemannian.Tensor.rieszDual (I := I) x (mvfderiv I f x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply Riemannian.Tensor.eq_rieszDual_iff_inner_eq.mpr
  exact inner_gradientFun g f x

private theorem gradient_contMDiffAt (g : SmoothRiemannianMetric I M)
    {m : ℕ∞} {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) ((m : ℕ∞ω) + 1) f x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) m
      (fun y => (⟨y, gradientFun g f y⟩ : TangentBundle I M)) x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I (m : ℕ∞ω) E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞)
      (by exact_mod_cast (le_top : m ≤ ⊤))
  let : IsManifold I ((m : ℕ∞ω) + 1) M := IsManifold.of_le
    (show (m : ℕ∞ω) + 1 ≤ ∞ from by exact_mod_cast (le_top : m + 1 ≤ ⊤))
  simp_rw [gradient_eq_riesz]
  apply Riemannian.Tensor.contMDiffAt_rieszDual x (mem_chart_source H x)
  intro j
  have hframe := (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := (m : ℕ∞ω)) x j)
  rw [TangentBundle.trivializationAt_baseSet] at hframe
  have hF := hframe.contMDiffAt ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
  have hT := (hf.contMDiffAt_tangentMap (m := (m : ℕ∞ω)) le_rfl).comp x hF
  have hS : ContMDiff 𝓘(ℝ).tangent 𝓘(ℝ) m
      (fun p : TangentBundle 𝓘(ℝ) ℝ => (show ℝ from p.2)) :=
    contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)
  have h := hS.contMDiffAt.comp x hT
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  change mvfderiv I f y (Riemannian.Tensor.chartLocalFrame x j y) =
    (tangentMap I 𝓘(ℝ) f
      (⟨y, Riemannian.Tensor.chartLocalFrame x j y⟩ : TangentBundle I M)).2
  rw [tangentMap_snd, mvfderiv_apply_eq_mfderiv_apply]

/-- The original gradient of a smooth germ is a smooth vector-field germ. -/
theorem gradientFun_contMDiffAt (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (T% fun y => gradientFun g f y) x := by
  exact gradient_contMDiffAt (m := ⊤) g (by simpa only [ENat.coe_top_add_one] using hf)

/-- A C2 scalar germ gives a C1 germ of the original gradient. -/
theorem gradientFun_contMDiffAt_one (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% fun y => gradientFun g f y) x := by
  exact gradient_contMDiffAt (m := 1) g
    (by simpa only [WithTop.coe_one, one_add_one_eq_two] using hf)

/-- Global smoothness uses the same original gradient at every point. -/
theorem gradientFun_smooth (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% fun y => gradientFun g f y) :=
  fun _ => gradientFun_contMDiffAt g hf.contMDiffAt

end DifferentialGeometry.Geometry.Operator

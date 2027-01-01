import Continuation.SignatureChartConnection.Contraction
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-! Original tangent-field coordinates and original chart-defined covariant derivative. -/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold Topology ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
def chartRepAt (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) : ℝ → E :=
  fun s => (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt ℝ (γ s) (V s)

omit [Module.Finite ℝ E] in
@[simp] lemma chartRepAt_apply (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (t s : ℝ) :
    chartRepAt (I := I) γ V t s =
      (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt ℝ (γ s) (V s) := rfl

omit [Module.Finite ℝ E] in
private theorem trivialization_eventuallyEq_chartRepAt
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (hγ : ContinuousAt γ t) :
    (fun s => ((trivializationAt E (TangentSpace I) (γ t))
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ s) (V s))).2)
      =ᶠ[𝓝 t] chartRepAt (I := I) γ V t := by
  have hmem : γ t ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hpre : γ ⁻¹' (trivializationAt E (TangentSpace I) (γ t)).baseSet ∈ 𝓝 t :=
    hγ.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) (γ t)).open_baseSet.mem_nhds hmem)
  filter_upwards [hpre] with s hs
  rw [chartRepAt_apply]
  simp only [TotalSpace.mk']
  rw [(trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt_apply (R := ℝ)]
  rw [(trivializationAt E (TangentSpace I) (γ t)).coe_linearMapAt_of_mem hs]

omit [Module.Finite ℝ E] in
theorem mdifferentiableAt_tangentField_iff
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {t : ℝ} :
    MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun s => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (γ s) (V s) : TangentBundle I M)) t ↔
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
        DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t := by
  let F : ℝ → TangentBundle I M := fun s =>
    TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ s) (V s)
  rw [mdifferentiableAt_totalSpace]
  change MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun s => ((trivializationAt E (TangentSpace I) (γ t)) (F s)).2) t ↔ _
  apply and_congr_right
  intro hγ
  rw [mdifferentiableAt_iff_differentiableAt]
  exact (trivialization_eventuallyEq_chartRepAt (V := V) hγ.continuousAt).differentiableAt_iff

omit [Module.Finite ℝ E] in
theorem contMDiffAt_tangentField_iff
    {n : ℕ∞} {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {t : ℝ} :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n
      (fun s => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (γ s) (V s) : TangentBundle I M)) t ↔
      ContMDiffAt 𝓘(ℝ, ℝ) I n γ t ∧
        ContDiffAt ℝ n (chartRepAt (I := I) γ V t) t := by
  let F : ℝ → TangentBundle I M := fun s =>
    TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ s) (V s)
  rw [Bundle.contMDiffAt_totalSpace]
  change ContMDiffAt 𝓘(ℝ, ℝ) I n γ t ∧
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n
      (fun s => ((trivializationAt E (TangentSpace I) (γ t)) (F s)).2) t ↔ _
  apply and_congr_right
  intro hγ
  have heq := trivialization_eventuallyEq_chartRepAt (V := V) hγ.continuousAt
  rw [contMDiffAt_iff_contDiffAt]
  exact ⟨fun h => h.congr_of_eventuallyEq heq.symm,
    fun h => h.congr_of_eventuallyEq heq⟩

def covDerivAlong (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) : TangentSpace I (γ t) :=
  (trivializationAt E (TangentSpace I) (γ t)).symmL ℝ (γ t)
    (chartCovDerivAlong (I := I) g (γ t) γ (chartRepAt (I := I) γ V t) t)

@[simp] lemma covDerivAlong_def (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    covDerivAlong (I := I) g γ V t =
      (trivializationAt E (TangentSpace I) (γ t)).symmL ℝ (γ t)
        (chartCovDerivAlong (I := I) g (γ t) γ (chartRepAt (I := I) γ V t) t) := rfl

lemma covDerivAlong_chartCoord (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt ℝ (γ t)
        (covDerivAlong (I := I) g γ V t) =
      chartCovDerivAlong (I := I) g (γ t) γ (chartRepAt (I := I) γ V t) t := by
  have hmem : γ t ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  rw [covDerivAlong_def]
  exact (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt_symmL
    (R := ℝ) hmem _

lemma covDerivAlong_eq_zero_iff (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    covDerivAlong (I := I) g γ V t = 0 ↔
      chartCovDerivAlong (I := I) g (γ t) γ (chartRepAt (I := I) γ V t) t = 0 := by
  constructor
  · intro h
    have := covDerivAlong_chartCoord (I := I) g γ V t
    rw [h, map_zero] at this
    exact this.symm
  · intro h
    rw [covDerivAlong_def, h, map_zero]

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

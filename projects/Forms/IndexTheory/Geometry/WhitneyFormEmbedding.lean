import DifferentialGeometry.Geometry.Metric.NeighborhoodRetraction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# Whitney embedding of form bundles

A Whitney embedding of a compact manifold into `ℝⁿ` with a smooth retraction embeds the bundle of
`k`-forms into the trivial bundle `Λᵏ(ℝⁿ)*`. Form-valued kernels transfer to matrix kernels,
compatibly with composition, and kernels continuous in tangent-bundle charts transfer to jointly
continuous matrix kernels.
-/
noncomputable section
open Set Filter Function Manifold Bundle
open scoped Topology ContDiff Manifold

namespace IndexTheory

/-! ### Embedding the form bundles of a compact manifold into a trivial bundle (APS step A2.2)

For a compact manifold `M` (model `𝓘(ℝ, E)`), a Whitney embedding `e : M → V = ℝⁿ` with a smooth
neighbourhood retraction `r` (`r ∘ e = id`) gives, at every point, `J_x = de_x : T_xM → V` and its
left inverse `P_x = dr_{e x} : V → T_xM`. Pulling back along `P_x` embeds `k`-covectors of `M`
into the fixed space `G_k = Λᵏ V*` (`ι_x α = α ∘ P_x`), with left inverse `ρ_x β = β ∘ J_x`.
A form-valued kernel `K(x, y) : Λᵏ T*_yM → Λᵏ T*_xM` which is continuous in bundle charts becomes
the continuous matrix kernel `K̃(x, y) = ι_x ∘ K(x, y) ∘ ρ_y : G_k → G_k`. -/

namespace Whitney

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A Whitney embedding with a smooth neighbourhood retraction. -/
structure Data where
  n : ℕ
  e : M → EuclideanSpace ℝ (Fin n)
  r : EuclideanSpace ℝ (Fin n) → M
  U : Set (EuclideanSpace ℝ (Fin n))
  smooth_e : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e
  isOpen_U : IsOpen U
  range_subset : range e ⊆ U
  smoothOn_r : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ r U
  r_e : ∀ p, r (e p) = p

theorem nonempty_data [CompactSpace M] [T2Space M] [Nonempty M] : Nonempty (Data E M) := by
  obtain ⟨n, e, r, U, he, -, -, hU, hrange, hr, hre⟩ :=
    DifferentialGeometry.Geometry.exists_compact_embedding_and_retraction (E := E) (M := M)
  exact ⟨⟨n, e, r, U, he, hU, hrange, hr, hre⟩⟩

namespace Data

variable {E M} (W : Data E M)

/-- `J_x = de_x : T_xM → V`. -/
def J (x : M) : E →L[ℝ] EuclideanSpace ℝ (Fin W.n) :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n)) W.e x

/-- `P_x = dr_{e x} : V → T_xM`. -/
def P (x : M) : EuclideanSpace ℝ (Fin W.n) →L[ℝ] E :=
  mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n)) 𝓘(ℝ, E) W.r (W.e x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem contMDiffAt_r (x : M) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n)) 𝓘(ℝ, E) ∞ W.r (W.e x) :=
  W.smoothOn_r.contMDiffAt (W.isOpen_U.mem_nhds (W.range_subset (mem_range_self x)))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- `P_x` is a left inverse of `J_x`. -/
theorem P_comp_J (x : M) : (W.P x).comp (W.J x) = ContinuousLinearMap.id ℝ E := by
  have hr := (W.contMDiffAt_r x).mdifferentiableAt (by simp)
  have he := (W.smooth_e x).mdifferentiableAt (by simp)
  have h := mfderiv_comp x hr he
  have hid : W.r ∘ W.e = id := funext W.r_e
  rw [hid, mfderiv_id] at h
  exact h.symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem P_J_apply (x : M) (v : E) : W.P x (W.J x v) = v :=
  congrArg (fun L : E →L[ℝ] E => L v) (W.P_comp_J x)

/-- The embedding `ι_x : Λᵏ T*_xM → Λᵏ V*`, `α ↦ α ∘ P_x`. -/
def ι (k : ℕ) (x : M) :
    (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (W.P x)

/-- The restriction `ρ_x : Λᵏ V* → Λᵏ T*_xM`, `β ↦ β ∘ J_x`. -/
def ρ (k : ℕ) (x : M) :
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (W.J x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem ρ_ι (k : ℕ) (x : M) (α : E [⋀^Fin k]→L[ℝ] ℝ) : W.ρ k x (W.ι k x α) = α := by
  ext v
  simp only [ρ, ι, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact W.P_J_apply x (v i)

/-- The transferred kernel `K̃(x, y) = ι_x ∘ K(x, y) ∘ ρ_y`. -/
def transfer (k : ℕ) (K : M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) (x y : M) :
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (W.ι k x).comp ((K x y).comp (W.ρ k y))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The kernel is recovered from its transfer: `K(x, y) = ρ_x ∘ K̃(x, y) ∘ ι_y`. -/
theorem ρ_transfer_ι (k : ℕ) (K : M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
    (x y : M) : (W.ρ k x).comp ((W.transfer k K x y).comp (W.ι k y)) = K x y := by
  ext1 α
  simp only [transfer, ContinuousLinearMap.comp_apply, ρ_ι]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Transfer is compatible with composition: `K̃₁(x,y) ∘ K̃₂(y,z) = (K₁(x,y) ∘ K₂(y,z))~`. -/
theorem transfer_comp_transfer (k : ℕ)
    (K₁ K₂ : M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) (x y z : M) :
    (W.transfer k K₁ x y).comp (W.transfer k K₂ y z) =
      (W.ι k x).comp (((K₁ x y).comp (K₂ y z)).comp (W.ρ k z)) := by
  ext1 β
  simp only [transfer, ContinuousLinearMap.comp_apply, ρ_ι]

end Data

end Whitney

namespace Whitney
namespace Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Data E M)

/-- `P` in tangent coordinates centred at `x₀`. -/
def Pc (x₀ x : M) : EuclideanSpace ℝ (Fin W.n) →L[ℝ] E :=
  inTangentCoordinates 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n)) 𝓘(ℝ, E) W.e (fun x => W.r (W.e x))
    (fun x => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n)) 𝓘(ℝ, E) W.r (W.e x)) x₀ x

/-- `J` in tangent coordinates centred at `y₀`. -/
def Jc (y₀ y : M) : E →L[ℝ] EuclideanSpace ℝ (Fin W.n) :=
  inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n)) id W.e
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n)) W.e) y₀ y

theorem continuousAt_Pc (x₀ : M) : ContinuousAt (W.Pc x₀) x₀ := by
  have hf : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin W.n))) 𝓘(ℝ, E) ∞
      (Function.uncurry fun (_ : M) (v : EuclideanSpace ℝ (Fin W.n)) => W.r v) (x₀, W.e x₀) :=
    (W.contMDiffAt_r x₀).comp (x₀, W.e x₀) contMDiffAt_snd
  have h := ContMDiffAt.mfderiv (m := 0) (fun (_ : M) (v : EuclideanSpace ℝ (Fin W.n)) => W.r v)
    W.e hf ((W.smooth_e x₀).of_le (by simp)) (by simp)
  exact h.continuousAt

theorem continuousAt_Jc (y₀ : M) : ContinuousAt (W.Jc y₀) y₀ :=
  (ContMDiffAt.mfderiv_const (m := 0) (W.smooth_e y₀) (by simp)).continuousAt

theorem Pc_apply {x₀ x : M} (v : EuclideanSpace ℝ (Fin W.n)) :
    W.Pc x₀ x v = (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (W.r (W.e x₀))).continuousLinearMapAt ℝ
      (W.r (W.e x)) (W.P x v) := by
  simp only [Pc, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space]
  rfl

theorem Jc_apply {y₀ y : M} (v : E) :
    W.Jc y₀ y v = W.J y ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).symmL ℝ y v) := by
  simp only [Jc, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_model_space, id]
  rfl

/-- A form-valued kernel in bundle charts centred at `(x₀, y₀)`. -/
def chartKernel (k : ℕ) (K : M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
    (x₀ y₀ x y : M) : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ x)).comp
    ((K x y).comp (ContinuousAlternatingMap.compContinuousLinearMapCLM
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).continuousLinearMapAt ℝ y)))

private theorem compCLM_compCLM {k : ℕ} {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (β : E₃ [⋀^Fin k]→L[ℝ] ℝ) (g : E₂ →L[ℝ] E₃) (h : E₁ →L[ℝ] E₂) :
    (β.compContinuousLinearMap g).compContinuousLinearMap h = β.compContinuousLinearMap (g.comp h) := by
  ext v
  rfl

/-- In charts centred at `(r (e x₀), y₀)` the transfer factors through the chart kernel. -/
theorem transfer_eq_chart (k : ℕ)
    (K : M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) {x₀ y₀ x y : M}
    (hx : x ∈ (chartAt E (W.r (W.e x₀))).source) (hy : y ∈ (chartAt E y₀).source) :
    W.transfer k K x y =
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (W.Pc x₀ x)).comp
        ((chartKernel k K (W.r (W.e x₀)) y₀ x y).comp
          (ContinuousAlternatingMap.compContinuousLinearMapCLM (W.Jc y₀ y))) := by
  have hbx : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (W.r (W.e x₀))).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have hby : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have hP : ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (W.r (W.e x₀))).symmL ℝ x).comp
      (W.Pc x₀ x) = W.P x := by
    ext1 v
    rw [ContinuousLinearMap.comp_apply, Pc_apply, W.r_e x]
    exact Trivialization.symmL_continuousLinearMapAt _ hbx _
  have hJ : (W.Jc y₀ y).comp ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).continuousLinearMapAt ℝ y) =
      W.J y := by
    ext1 v
    rw [ContinuousLinearMap.comp_apply, Jc_apply]
    exact congrArg (W.J y) (Trivialization.symmL_continuousLinearMapAt _ hby _)
  ext1 β
  simp only [transfer, ι, ρ, ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
  rw [← hP, ← hJ]
  rfl

/-- The transfer in charts centred at `(x₀, y₀)`. -/
def chartTransfer (k : ℕ) (K : M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
    (x₀ y₀ : M) (p : M × M) :
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (W.Pc x₀ p.1)).comp
    ((chartKernel k K x₀ y₀ p.1 p.2).comp
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (W.Jc y₀ p.2)))

theorem continuousAt_chartTransfer (k : ℕ)
    (K : M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) (x₀ y₀ : M)
    (hK : ContinuousAt (fun p : M × M => chartKernel k K x₀ y₀ p.1 p.2) (x₀, y₀)) :
    ContinuousAt (W.chartTransfer k K x₀ y₀) (x₀, y₀) := by
  have hP := (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin W.n)) (F := E) (G := ℝ) (ι := Fin k)).continuousAt.comp
      ((W.continuousAt_Pc x₀).comp (continuousAt_fst (p := ((x₀, y₀) : M × M))))
  have hJ := (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ)
    (E := E) (F := EuclideanSpace ℝ (Fin W.n)) (G := ℝ) (ι := Fin k)).continuousAt.comp
      ((W.continuousAt_Jc y₀).comp (continuousAt_snd (p := ((x₀, y₀) : M × M))))
  exact hP.clm_comp (hK.clm_comp hJ)

/-- **Continuity of transferred kernels.** If a form-valued kernel is continuous in bundle charts,
its transfer `K̃(x, y) = ι_x ∘ K(x, y) ∘ ρ_y : Λᵏ V* → Λᵏ V*` is jointly continuous. -/
theorem continuous_transfer (k : ℕ)
    (K : M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
    (hK : ∀ x₀ y₀, ContinuousAt (fun p : M × M => chartKernel k K x₀ y₀ p.1 p.2) (x₀, y₀)) :
    Continuous fun p : M × M => W.transfer k K p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  have hb : W.r (W.e x₀) = x₀ := W.r_e x₀
  have hK' : ContinuousAt (fun p : M × M => chartKernel k K (W.r (W.e x₀)) y₀ p.1 p.2) (x₀, y₀) := by
    have h := hK x₀ y₀
    rwa [show (fun p : M × M => chartKernel k K x₀ y₀ p.1 p.2) =
      fun p => chartKernel k K (W.r (W.e x₀)) y₀ p.1 p.2 by rw [hb]] at h
  have hx₀ : x₀ ∈ (chartAt E (W.r (W.e x₀))).source := by rw [hb]; exact mem_chart_source E x₀
  have h1 : (chartAt E (W.r (W.e x₀))).source ×ˢ (chartAt E y₀).source ∈ 𝓝 ((x₀, y₀) : M × M) :=
    prod_mem_nhds ((chartAt E (W.r (W.e x₀))).open_source.mem_nhds hx₀)
      ((chartAt E y₀).open_source.mem_nhds (mem_chart_source E y₀))
  have hP := (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin W.n)) (F := E) (G := ℝ) (ι := Fin k)).continuousAt.comp
      ((W.continuousAt_Pc x₀).comp (continuousAt_fst (p := ((x₀, y₀) : M × M))))
  have hJ := (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ)
    (E := E) (F := EuclideanSpace ℝ (Fin W.n)) (G := ℝ) (ι := Fin k)).continuousAt.comp
      ((W.continuousAt_Jc y₀).comp (continuousAt_snd (p := ((x₀, y₀) : M × M))))
  exact (hP.clm_comp (hK'.clm_comp hJ)).congr
    (Filter.eventuallyEq_of_mem h1 fun p hp => (W.transfer_eq_chart k K hp.1 hp.2).symm)

end Data
end Whitney

end IndexTheory

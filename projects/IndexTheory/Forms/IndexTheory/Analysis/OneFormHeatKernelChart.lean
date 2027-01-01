import IndexTheory.Analysis.OneFormHeatKernelSmoothness
import IndexTheory.Geometry.HodgeLaplacianOneForm4

/-!
# Chart continuity of the one-form heat kernel

The smooth section `oneFormHeatKernelSection`, read in tangent-bundle charts, is continuous; this
is the form consumed by the Whitney transfer of kernels to a trivial bundle.
-/

noncomputable section

namespace IndexTheory

open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff


section OneFormKernelChart
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : ManifoldOrientation 𝓘(ℝ, E) M 4)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- A smooth section over `M × M`, read in a fixed trivialization, is continuous. The bundle instances are passed
as ordinary implicit arguments, so that they are unified from the section. -/
theorem continuousAt_trivializationAt_contMDiffSection_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M × M → Type*} {tot : TopologicalSpace (TotalSpace F V)}
    {top : ∀ b, TopologicalSpace (V b)} {fb : @FiberBundle (M × M) F _ _ V tot top}
    (s : @ContMDiffSection ℝ _ (E × E) _ _ (ModelProd E E) _ (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (M × M) _ _
      F _ _ ∞ V tot top fb) (p₀ : M × M) :
    ContinuousAt (fun p => (@trivializationAt (M × M) F _ _ V tot top fb p₀
      (TotalSpace.mk' F p (@ContMDiffSection.toFun ℝ _ (E × E) _ _ (ModelProd E E) _
        (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (M × M) _ _ F _ _ ∞ V tot top fb s p))).2) p₀ := by
  let _ := tot
  let _ := top
  let _ := fb
  have hc := (@ContMDiffSection.contMDiff_toFun ℝ _ (E × E) _ _ (ModelProd E E) _
    (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (M × M) _ _ F _ _ ∞ V tot top fb s p₀).continuousAt
  have hmem : TotalSpace.mk' F p₀ (s.toFun p₀) ∈ (trivializationAt F V p₀).source := by
    rw [(trivializationAt F V p₀).mem_source]
    exact mem_baseSet_trivializationAt F V p₀
  have h1 : ContinuousAt (⇑(trivializationAt F V p₀)) (TotalSpace.mk' F p₀ (s.toFun p₀)) :=
    (trivializationAt F V p₀).continuousOn.continuousAt
      ((trivializationAt F V p₀).open_source.mem_nhds hmem)
  exact continuous_snd.continuousAt.comp
    (ContinuousAt.comp (f := fun p => TotalSpace.mk' F p (s.toFun p)) h1 hc)

/-- **Chart continuity of the one-form heat kernel**: in the bundle trivializations centred at
`x₀` and `y₀`, `(x, y) ↦ τ_{x₀}(x) ∘ K_t(x, y) ∘ τ_{y₀}(y)⁻¹` is continuous at `(x₀, y₀)`. -/
theorem continuousAt_oneFormHeatKernel_inChart (t : ℝ) (ht : 0 < t) (x₀ y₀ : M) :
    ContinuousAt (fun p : M × M =>
      ((trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
        (fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) x₀).continuousLinearMapAt ℝ p.1).comp
      ((oneFormHeatKernel g o t ht p.1 p.2).comp
      ((trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
        (fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) y₀).symmL ℝ p.2))) (x₀, y₀) := by
  have hc := continuousAt_trivializationAt_contMDiffSection_prod (oneFormHeatKernelSection g o t ht) (x₀, y₀)
  refine hc.congr ?_
  have hnx := (continuous_fst.tendsto ((x₀, y₀) : M × M))
    ((chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀))
  have hny := (continuous_snd.tendsto ((x₀, y₀) : M × M))
    ((chartAt E y₀).open_source.mem_nhds (mem_chart_source E y₀))
  filter_upwards [hnx, hny] with z hx hy
  apply ContinuousLinearMap.ext
  intro v
  let ex := trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
    (fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) x₀
  let ey := trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
    (fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) y₀
  let fx : C^∞⟮𝓘(ℝ, E).prod 𝓘(ℝ, E), M × M; 𝓘(ℝ, E), M⟯ := ContMDiffMap.fst
  let fy : C^∞⟮𝓘(ℝ, E).prod 𝓘(ℝ, E), M × M; 𝓘(ℝ, E), M⟯ := ContMDiffMap.snd
  have hx' : z.1 ∈ ex.baseSet := ⟨hx, Set.mem_univ _⟩
  have hy' : z.2 ∈ ey.baseSet := ⟨hy, Set.mem_univ _⟩
  have hpx : z ∈ (ex.pullback fx).baseSet := hx'
  have hpy : z ∈ (ey.pullback fy).baseSet := hy'
  change (ex.pullback fx).continuousLinearMapAt ℝ z
      (oneFormHeatKernel g o t ht z.1 z.2 ((ey.pullback fy).symmL ℝ z v)) =
    ex.continuousLinearMapAt ℝ z.1 (oneFormHeatKernel g o t ht z.1 z.2 (ey.symmL ℝ z.2 v))
  have hsymm : (ey.pullback fy).symmL ℝ z v = ey.symmL ℝ z.2 v := by
    rw [(ey.pullback fy).symmL_apply hpy, ey.symmL_apply hy', (ey.pullback fy).symm_apply hpy]
    rfl
  rw [hsymm]
  erw [(ex.pullback fx).continuousLinearMapAt_apply_of_mem ℝ hpx]

end OneFormKernelChart

section OneFormKernelChart2
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : ManifoldOrientation 𝓘(ℝ, E) M 4)

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
/-- The trivialization of the one-covector bundle is precomposition with the inverse tangent
trivialization. -/
theorem oneFormFiber_continuousLinearMapAt_trivializationAt {x₀ x : M} (hx : x ∈ (chartAt E x₀).source)
    (L : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) :
    (trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ) (fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ)
      x₀).continuousLinearMapAt ℝ x L =
      L.compContinuousLinearMap ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ x) := by
  rw [(trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
    (fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) x₀).continuousLinearMapAt_apply_of_mem ℝ
    ⟨hx, Set.mem_univ x⟩]
  exact DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply (IM := 𝓘(ℝ, E)) (M := M)
    1 x₀ x L

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
/-- The inverse trivialization of the one-covector bundle is precomposition with the tangent
trivialization. -/
theorem oneFormFiber_symmL_trivializationAt {y₀ y : M} (hy : y ∈ (chartAt E y₀).source) (β : E [⋀^Fin 1]→L[ℝ] ℝ) :
    (trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ) (fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ)
      y₀).symmL ℝ y β =
      β.compContinuousLinearMap
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).continuousLinearMapAt ℝ y) := by
  have hb : y ∈ (trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
      (fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) y₀).baseSet := ⟨hy, Set.mem_univ y⟩
  have hbT : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have h1 := (trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
    (fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) y₀).symmL_continuousLinearMapAt (R := ℝ) hb
    (β.compContinuousLinearMap
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).continuousLinearMapAt ℝ y))
  have h2 : (trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
      (fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) y₀).continuousLinearMapAt ℝ y
      (β.compContinuousLinearMap
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).continuousLinearMapAt ℝ y)) = β := by
    rw [oneFormFiber_continuousLinearMapAt_trivializationAt hy]
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact Trivialization.continuousLinearMapAt_symmL _ hbT _
  rw [h2] at h1
  exact h1


/-- **The one-form heat kernel is continuous in tangent-bundle charts**: with `τ` the tangent
trivializations centred at `x₀` and `y₀`, `(x, y) ↦ (β ↦ K_t(x, y)(β ∘ τ_{y₀}(y)) ∘ τ_{x₀}(x)⁻¹)`
is continuous at `(x₀, y₀)`. This is the form used by `Whitney.Data.continuous_transfer`
(it is `Whitney.Data.chartKernel 1 K x₀ y₀` unfolded). -/
theorem continuousAt_oneFormHeatKernel_tangentChart (t : ℝ) (ht : 0 < t) (x₀ y₀ : M) :
    ContinuousAt (fun p : M × M =>
      (ContinuousAlternatingMap.compContinuousLinearMapCLM
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ p.1)).comp
        ((oneFormHeatKernel g o t ht p.1 p.2).comp
          (ContinuousAlternatingMap.compContinuousLinearMapCLM
            ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).continuousLinearMapAt ℝ p.2))))
      (x₀, y₀) := by
  refine (continuousAt_oneFormHeatKernel_inChart g o t ht x₀ y₀).congr ?_
  have hnx := (continuous_fst.tendsto ((x₀, y₀) : M × M))
    ((chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀))
  have hny := (continuous_snd.tendsto ((x₀, y₀) : M × M))
    ((chartAt E y₀).open_source.mem_nhds (mem_chart_source E y₀))
  filter_upwards [hnx, hny] with z hx hy
  ext1 β
  simp only [ContinuousLinearMap.comp_apply]
  rw [oneFormFiber_symmL_trivializationAt hy, oneFormFiber_continuousLinearMapAt_trivializationAt hx]
  rfl

end OneFormKernelChart2

end IndexTheory

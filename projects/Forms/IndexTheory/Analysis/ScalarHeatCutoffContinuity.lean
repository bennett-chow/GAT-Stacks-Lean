import DifferentialGeometry.Analysis.Heat.Kernel.Smoothness
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! # Joint smoothness of the scalar heat cutoff error and its Laplacian

The scalar operator `laplacian (LeviCivita g) g` is the trace-Hessian Laplacian;
its negative is the nonnegative zero-form Hodge Laplacian. All statements retain
the actual heat kernel and are joint in positive time and both spatial variables.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
private theorem contMDiff_heatParameterSwap :
    ContMDiff ((𝓘(ℝ).prod I).prod I) (𝓘(ℝ).prod (I.prod I)) ∞
      (fun q : (ℝ × M) × M => (q.1.1, q.2, q.1.2)) := by
  have hfst : ContMDiff ((𝓘(ℝ).prod I).prod I) (𝓘(ℝ).prod I) ∞
      (fun q : (ℝ × M) × M => q.1) := contMDiff_fst
  have ht : ContMDiff ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × M) × M => q.1.1) := contMDiff_fst.comp hfst
  have hy : ContMDiff ((𝓘(ℝ).prod I).prod I) I ∞
      (fun q : (ℝ × M) × M => q.1.2) := contMDiff_snd.comp hfst
  have hx : ContMDiff ((𝓘(ℝ).prod I).prod I) I ∞
      (fun q : (ℝ × M) × M => q.2) := contMDiff_snd
  exact ht.prodMk (hx.prodMk hy)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
private theorem contMDiff_heatParameterUnswap :
    ContMDiff (𝓘(ℝ).prod (I.prod I)) ((𝓘(ℝ).prod I).prod I) ∞
      (fun q : ℝ × M × M => ((q.1, q.2.2), q.2.1)) := by
  have hsnd : ContMDiff (𝓘(ℝ).prod (I.prod I)) (I.prod I) ∞
      (fun q : ℝ × M × M => q.2) := contMDiff_snd
  have ht : ContMDiff (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => q.1) := contMDiff_fst
  have hx : ContMDiff (𝓘(ℝ).prod (I.prod I)) I ∞
      (fun q : ℝ × M × M => q.2.1) := contMDiff_fst.comp hsnd
  have hy : ContMDiff (𝓘(ℝ).prod (I.prod I)) I ∞
      (fun q : ℝ × M × M => q.2.2) := contMDiff_snd.comp hsnd
  exact (ht.prodMk hy).prodMk hx

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
private theorem contMDiffOn_heatParameterSwap_comp
    {f : ℝ → M → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => f q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) :
    ContMDiffOn ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × M) × M => f q.1.1 q.2 q.1.2)
      ((Ioi 0 ×ˢ (univ : Set M)) ×ˢ univ) := by
  exact hf.comp (contMDiff_heatParameterSwap (I := I) (M := M)).contMDiffOn
    (fun q hq => ⟨hq.1.1, mem_univ _⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
private theorem contMDiffOn_heatParameterUnswap_comp
    {f : (ℝ × M) → M → ℝ}
    (hf : ContMDiffOn ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × M) × M => f q.1 q.2)
      ((Ioi 0 ×ˢ (univ : Set M)) ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => f (q.1,q.2.2) q.2.1) (Ioi 0 ×ˢ univ) := by
  exact hf.comp (contMDiff_heatParameterUnswap (I := I) (M := M)).contMDiffOn
    (fun q hq => ⟨⟨hq.1, mem_univ _⟩, mem_univ _⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
private theorem contMDiffOn_heatSpatialCutoff (χ : C^∞⟮I, M; ℝ⟯) :
    ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => χ q.2.1) (Ioi 0 ×ˢ univ) := by
  have hsnd : ContMDiff (𝓘(ℝ).prod (I.prod I)) (I.prod I) ∞
      (fun q : ℝ × M × M => q.2) := contMDiff_snd
  have hx : ContMDiff (𝓘(ℝ).prod (I.prod I)) I ∞
      (fun q : ℝ × M × M => q.2.1) := contMDiff_fst.comp hsnd
  exact (χ.contMDiff.comp hx).contMDiffOn

private theorem contMDiffOn_laplacian_heatParameterSwap
    (g : SmoothRiemannianMetric I M) {f : ℝ → M → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => f q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) :
    ContMDiffOn ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × M) × M => laplacian (LeviCivita g) g
        (fun x => f q.1.1 x q.1.2) q.2)
      ((Ioi 0 ×ˢ (univ : Set M)) ×ˢ univ) := by
  exact contMDiffOn_laplacian_leviCivita_prod_of_isOpen
    (I := I) (M := M) (P := ℝ × M) (IP := 𝓘(ℝ).prod I)
    (f := fun p : ℝ × M => fun x : M => f p.1 x p.2) g
    ((isOpen_Ioi.prod isOpen_univ).prod isOpen_univ)
    (contMDiffOn_heatParameterSwap_comp hf)

private theorem contMDiffOn_laplacian_first_spatial
    (g : SmoothRiemannianMetric I M) {f : ℝ → M → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => f q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => laplacian (LeviCivita g) g
        (fun x => f q.1 x q.2.2) q.2.1) (Ioi 0 ×ˢ univ) := by
  exact contMDiffOn_heatParameterUnswap_comp
    (f := fun p : ℝ × M => laplacian (LeviCivita g) g (fun x => f p.1 x p.2))
    (contMDiffOn_laplacian_heatParameterSwap g hf)

private theorem contMDiffOn_cutoff_laplacian
    (g : SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯)
    {f : ℝ → M → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => f q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => laplacian (LeviCivita g) g
        (fun x => χ x * f q.1 x q.2.2) q.2.1) (Ioi 0 ×ˢ univ) := by
  exact contMDiffOn_laplacian_first_spatial g
    (f := fun t x y => χ x * f t x y)
    ((contMDiffOn_heatSpatialCutoff χ).mul hf)

private theorem contMDiffOn_cutoff_residual
    (g : SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯)
    {f : ℝ → M → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => f q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => χ q.2.1 * laplacian (LeviCivita g) g
        (fun x => f q.1 x q.2.2) q.2.1 -
        laplacian (LeviCivita g) g (fun x => χ x * f q.1 x q.2.2) q.2.1)
      (Ioi 0 ×ˢ univ) := by
  exact ((contMDiffOn_heatSpatialCutoff χ).mul
    (contMDiffOn_laplacian_first_spatial g (f := f) hf)).sub
      (contMDiffOn_cutoff_laplacian g χ hf)

private theorem contMDiffOn_cutoff_residual_laplacian
    (g : SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯)
    {f : ℝ → M → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => f q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => laplacian (LeviCivita g) g
        (fun x => χ x * laplacian (LeviCivita g) g
          (fun z => f q.1 z q.2.2) x -
          laplacian (LeviCivita g) g (fun z => χ z * f q.1 z q.2.2) x) q.2.1)
      (Ioi 0 ×ˢ univ) := by
  exact contMDiffOn_laplacian_first_spatial g
    (f := fun t x y => χ x * laplacian (LeviCivita g) g (fun z => f t z y) x -
      laplacian (LeviCivita g) g (fun z => χ z * f t z y) x)
    (contMDiffOn_cutoff_residual g χ (f := f) hf)

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M]
variable (g : SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯)

/-- The nonnegative scalar Laplacian of a cutoff heat column is jointly smooth
in positive time and both spatial variables. -/
theorem contMDiffOn_scalarHeatKernel_cutoff_hodgeLaplacian :
    ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => -laplacian (LeviCivita g) g
        (fun x => χ x * heatKernel g q.1 x q.2.2) q.2.1) (Ioi 0 ×ˢ univ) := by
  exact (contMDiffOn_cutoff_laplacian g χ (f := heatKernel g)
    (contMDiffOn_heatKernel g)).neg

/-- The actual scalar heat cutoff residual is jointly smooth at positive times. -/
theorem contMDiffOn_scalarHeatKernel_cutoff_residual :
    ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => χ q.2.1 * laplacian (LeviCivita g) g
        (fun x => heatKernel g q.1 x q.2.2) q.2.1 -
        laplacian (LeviCivita g) g (fun x => χ x * heatKernel g q.1 x q.2.2) q.2.1)
      (Ioi 0 ×ˢ univ) := by
  exact contMDiffOn_cutoff_residual g χ (f := heatKernel g) (contMDiffOn_heatKernel g)

/-- The nonnegative scalar Laplacian of the actual cutoff residual remains
jointly smooth in positive time and both spatial variables. -/
theorem contMDiffOn_scalarHeatKernel_cutoff_residual_hodgeLaplacian :
    ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) ∞
      (fun q : ℝ × M × M => -laplacian (LeviCivita g) g
        (fun x => χ x * laplacian (LeviCivita g) g
          (fun z => heatKernel g q.1 z q.2.2) x -
          laplacian (LeviCivita g) g (fun z => χ z * heatKernel g q.1 z q.2.2) x) q.2.1)
      (Ioi 0 ×ˢ univ) := by
  exact (contMDiffOn_cutoff_residual_laplacian g χ (f := heatKernel g)
    (contMDiffOn_heatKernel g)).neg

end IndexTheory.Analysis

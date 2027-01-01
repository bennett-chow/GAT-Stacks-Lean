/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixGenerator
import RicciFlow.Analysis.Integration.Measure.MovingMetricIntegral

/-!
# Joint time regularity of the actual parametrix operator

Both the earlier and later times, and the geometric output point, vary. The
integration measure is the actual earlier Riemannian volume. The fixed input
is only continuous; no derivative of that input is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual operator on a fixed continuous input is jointly smooth in both
times and the output point at every positive gap. Earlier volume varies with
the earlier time and is not frozen when asserting this regularity. -/
theorem NormalParametrixAtlas.contMDiffOn_operator_joint_times
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ) {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    (φ : M → ℝ) (hφ : Continuous φ) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × ℝ) × M => normalParametrixOperator g d.coefficients d.domain
        d.radius N p.1.1 p.1.2 φ p.2)
      (((J ×ˢ J) ∩ {p : ℝ × ℝ | p.1 < p.2}) ×ˢ univ) := by
  let T : Set (ℝ × ℝ) := (J ×ˢ J) ∩ {p : ℝ × ℝ | p.1 < p.2}
  have hT : IsOpen T := (hJ.prod hJ).inter (isOpen_lt continuous_fst continuous_snd)
  let k : ((ℝ × ℝ) × M) × M → ℝ := fun z =>
    normalParametrix g d.coefficients d.domain d.radius N z.1.1.1
      (z.1.1.2, z.2, z.1.2)
  have hk : ContMDiffOn (((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      k ((T ×ˢ univ) ×ˢ univ) := by
    have h := contMDiffOn_normalParametrix g d.coefficients d.isOpen_domain d.base d.radius N
      d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero
    exact h.comp (contMDiff_fst.fst.fst.prodMk
      (contMDiff_fst.fst.snd.prodMk (contMDiff_snd.prodMk contMDiff_fst.snd))).contMDiffOn
      (fun z hz => ⟨hz.1.1.2, d.full_base z.1.1.2 hz.1.1.1.2 z.2⟩)
  have hmetric : ContMDiffOn (((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ((ℝ × ℝ) × M) × M =>
        (⟨z.2, (g z.1.1.1).inner z.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      ((T ×ˢ univ) ×ˢ univ) :=
    hg.comp (contMDiff_fst.fst.fst.prodMk contMDiff_snd).contMDiffOn
      (fun _ hz => ⟨hJJ₀ hz.1.1.1.1, mem_univ _⟩)
  have h := ContMDiffOn.integral_smul_riemannianVolume_family
    (hT.prod isOpen_univ) (g 0) (fun p : (ℝ × ℝ) × M => g p.1.1) hmetric k hk φ hφ
  simpa only [normalParametrixOperator, k, smul_eq_mul, mul_comm] using h

end HeatParametrix

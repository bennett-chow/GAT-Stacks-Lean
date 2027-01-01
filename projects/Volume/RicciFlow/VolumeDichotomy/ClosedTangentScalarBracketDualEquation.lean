/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualTest

/-! # The actual Doob dual equation in physical time

Both densities solve the same original adjoint equation. Its volume-rate
terms cancel in their ratio, leaving the drift with the actual distinguished
kernel potential. No Ricci-flow or soliton equation is assumed here.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The literal dual test has the backward drift-heat derivative. The
potential, numerator and probability density all use the same original
kernel, pole and clock. -/
theorem closedTangent_doob_dual_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b d T t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (ht : t ∈ Ioo a d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (x : M) :
    let v := closedTangentDoobDualTest g K T p d ψ
    let f := kernelPotential g K t T p
    HasDerivAt (fun r => v r x)
      (-sliceLaplacian g t (v t) x +
        2*(g t).inner x (gradientFun (g t) f x) (gradientFun (g t) (v t) x)) t := by
  intro v f
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  let ρ (r : ℝ) (y : M) := K p T y r
  let η := adjointEvolution g K d (fun y => ψ y*ρ d y)
  have hρs : ContMDiff I 𝓘(ℝ) ∞ (ρ t) :=
    (hK.smooth.contMDiffOn_fixed_pole hTb p).comp_contMDiff
      (f := fun y : M => (t,y)) (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨⟨ht.1.le,ht.2.trans hdT⟩,mem_univ _⟩)
  have hρds : ContMDiff I 𝓘(ℝ) ∞ (ρ d) :=
    (hK.smooth.contMDiffOn_fixed_pole hTb p).comp_contMDiff
      (f := fun y : M => (d,y)) (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨⟨ht.1.le.trans ht.2.le,hdT⟩,mem_univ _⟩)
  have hA := hK.adjointTerminalDataLaw hg d
    ⟨ht.1.trans ht.2,hdT.le.trans hTb⟩ (fun y => ψ y*ρ d y) (hψ.mul hρds).continuous
  have hη : HasDerivAt (fun r => η r x)
      (-sliceLaplacian g t (η t) x-volumeRateWithin g a b t x*η t x) t :=
    (hA.2.2.1 t ⟨ht.1.le,ht.2⟩ x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hρ : HasDerivAt (fun r => ρ r x)
      (-sliceLaplacian g t (ρ t) x-volumeRateWithin g a b t x*ρ t x) t :=
    (hK.adjoint t T ht.1.le (ht.2.trans hdT) hTb p x).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans hdT))
  have hp (y : M) : 0 < ρ t y := hK.positive t T ht.1.le (ht.2.trans hdT) hTb p y
  have hvs : ContMDiff I 𝓘(ℝ) ∞ (v t) :=
    (closedTangent_doob_dual_joint_smooth hK hg le_rfl
      (ht.1.trans ht.2) hdT hTb p hψ).comp_contMDiff
        (f := fun y : M => (t,y)) (contMDiff_const.prodMk contMDiff_id)
        (fun _ => ⟨⟨ht.1.le,ht.2.le⟩,mem_univ _⟩)
  have hprod : (fun y => v t y*ρ t y) = η t := by
    funext y
    exact div_mul_cancel₀ _ (hp y).ne'
  have hd : perelmanDensity (Module.finrank ℝ E) (T-t) f = ρ t := by
    have hh := density_potential (Module.finrank ℝ E) (ρ t)
      (sub_pos.mpr (ht.2.trans hdT)) hp
    rw [perelmanPotential_eq_kernelPotential hK ht.1.le (ht.2.trans hdT) hTb p] at hh
    exact hh
  have hgrad : gradientFun (g t) (ρ t) x = -ρ t x • gradientFun (g t) f x := by
    simpa only [hd] using density_grad (g t) (Module.finrank ℝ E) (T-t) f x
  have hl := laplacian_mul_at (LeviCivita (g t)) (g t)
    (Eventually.of_forall (hvs.mdifferentiable (by simp)))
    (Eventually.of_forall (hρs.mdifferentiable (by simp)))
    (gradientFun_mdiffAt (g t) hvs x)
    (gradientFun_mdiffAt (g t) hρs x)
  rw [hprod,hgrad] at hl
  simp only [map_smul,smul_eq_mul] at hl
  rw [(g t).symm x (gradientFun (g t) (v t) x) (gradientFun (g t) f x)] at hl
  change sliceLaplacian g t (η t) x = v t x*sliceLaplacian g t (ρ t) x +
    ρ t x*sliceLaplacian g t (v t) x +
      2*(-ρ t x*((g t).inner x (gradientFun (g t) f x) (gradientFun (g t) (v t) x))) at hl
  have htprod := congrFun hprod x
  have hdv := hη.div hρ (hp x).ne'
  change HasDerivAt (fun r => η r x/ρ r x) _ t
  convert hdv using 1
  field_simp [(hp x).ne']
  rw [hl,← htprod]
  ring

end RicciFlow.VolumeDichotomy

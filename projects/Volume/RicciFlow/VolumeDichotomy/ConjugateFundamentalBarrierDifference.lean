/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierPotential

/-! # Subtracting the actual proper caloric barrier -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

theorem conjugateFundamentalProperBarrier_sub_heat
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q a t η : ℝ} (hQ : 0 < Q) (ht : t < Q) (U : ℝ → M → ℝ)
    (hU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (U t))
    (hheat : ∀ x, HasDerivAt (fun s => U s x)
      (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
        (localSignScaledMetric hn Q hQ t) (U t) x) t) (x : M) :
    HasDerivAt (fun s => U s x-η*conjugateFundamentalProperBarrier hn Q a s x)
      (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
        (localSignScaledMetric hn Q hQ t)
        (fun y => U t y-η*conjugateFundamentalProperBarrier hn Q a t y) x) t := by
  let G := localSignScaledMetric hn Q hQ t
  let B := conjugateFundamentalProperBarrier hn Q a t
  have hB : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ B :=
    contMDiff_const.add (scalarCanonicalPotential_smooth hn (t/Q))
  have hηB : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => η*B y) := contMDiff_const.mul hB
  have hlsub := laplacian_sub_at_of_contMDiffAt (LeviCivita G) G
    (hU.contMDiffAt (x := x)) (hηB.contMDiffAt (x := x))
  have hgrad := (gradientFun_contMDiffAt G (hB.contMDiffAt (x := x))).mdifferentiableAt
    (by simp)
  have hlsmul := laplacian_smul_at (LeviCivita G) G η
    (Eventually.of_forall (hB.mdifferentiable (by simp))) hgrad
  have hd := (hheat x).sub
    ((conjugateFundamentalProperBarrier_heat hn hdim (a := a) hQ ht x).const_mul η)
  convert hd using 1
  rw [hlsub]
  exact congrArg (fun v => laplacian (LeviCivita G) G (U t) x-v) hlsmul

end RicciFlow.VolumeDichotomy

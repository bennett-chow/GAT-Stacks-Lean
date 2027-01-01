/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPotential
import RicciFlow.Bamler.Entropy.PointedPotentialEvolution

/-! # Interior time derivative of the almost-radial function

Exact algebra behind Bamler III `eq_partialt_f_W` and `eq_partialt_yi2`.
The coordinate heat equations are required only at this interior time.
No extension to the kernel pole or endpoint derivative is asserted.
The potential convention agrees with Chow, Kotschwar and Munteanu,
Ricci Solitons in Dimensions Four and Higher,
`MSM293/tex/Chapter-06.tex`, `eq: Perelmans eq for f`.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The actual time derivative separates the scalar-soliton bracket, its
Laplacian trace and the coordinate heat contributions. -/
theorem almostRadialPotential_hasDerivAt
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b T t : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hheat : ∀ i x, HasDerivAt (fun s => y i s x) (sliceLaplacian S.base.metric t (y i t) x) t)
    (r : ℝ) (z x : M) :
    HasDerivAt (fun s => almostRadialPotential S.base.metric K T r z y s x)
      (4 * ((T - t) * sliceLaplacian S.base.metric t (kernelPotential S.base.metric K t T z) x -
        (Module.finrank ℝ E : ℝ) / 2 -
        (perelmanDifferentialBracket (S.base.metric t) (T - t)
          (kernelPotential S.base.metric K t T z) x -
          pointedNashEntropy S.base.metric K (T - r ^ 2) T z)) -
        2 * ∑ i : Fin k, y i t x * sliceLaplacian S.base.metric t (y i t) x) t := by
  have hf := kernelPotential_earlier_hasDerivAt S hS hflow hg hK ht hTb z x
  have hd := ((((hasDerivAt_id t).const_sub T).const_mul 4).fun_mul
    (hf.sub_const (pointedNashEntropy S.base.metric K (T - r ^ 2) T z))).sub
    (HasDerivAt.sum (u := Finset.univ) (fun i _ => (hheat i x).pow 2))
  convert hd using 1
  · funext s
    simp only [almostRadialPotential, Pi.sub_apply, Finset.sum_apply, Pi.pow_apply, id_eq]
  · norm_num only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [Finset.mul_sum]
    unfold perelmanDifferentialBracket sliceLaplacian
    field_simp [(sub_pos.mpr ht.2).ne']
    ring

end RicciFlow.Bamler.Structure

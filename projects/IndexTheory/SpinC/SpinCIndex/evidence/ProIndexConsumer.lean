import IndexTheory.Index.SpinCBundleDiracSmooth4
import IndexTheory.Index.SpinorL2Space4
import IndexTheory.Index.PairedOperatorFredholm
import IndexTheory.SpinCIndex.HeatSupertrace
import IndexTheory.SpinCIndex.EnergyEstimate

/-!
Original-Pro consumer: the same actual smooth chiral Dirac maps and L² fibers
are used throughout. Geometric H¹ carriers/extensions, compactness, coercivity,
Green and both forms of weak regularity remain explicit external inputs.
Pro's existing compact-error theorem DERIVES Fredholmness from these inputs;
the heat supertrace is then the independently defined quotient-cokernel index.
No characteristic-number identity or index comparison is assumed.
-/

noncomputable section

open Bundle Module.End ContinuousLinearMap
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff NNReal

namespace IndexTheory.SpinCIndex.ProIndexConsumer

section Abstract

variable {κp κm Ep Em Vp Vm Hp Hm : Type*}
  [NormedAddCommGroup Ep] [InnerProductSpace ℂ Ep]
  [NormedAddCommGroup Em] [InnerProductSpace ℂ Em]
  [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
  [NormedAddCommGroup Vm] [InnerProductSpace ℂ Vm] [CompleteSpace Vm]
  [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [CompleteSpace Hp]
  [NormedAddCommGroup Hm] [InnerProductSpace ℂ Hm] [CompleteSpace Hm]

theorem heat_supertrace_eq_fredholm_index
    (ip : Vp →L[ℂ] Hp) (Dp : Vp →L[ℂ] Hm)
    (im : Vm →L[ℂ] Hm) (Dm : Vm →L[ℂ] Hp)
    (f : Ep →ₗ[ℂ] Em) (g : Em →ₗ[ℂ] Ep)
    (Cp : SmoothEnergyCore ip Dp f g) (Cm : SmoothEnergyCore im Dm g f)
    (hp : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖ip v‖ ^ 2 + ‖Dp v‖ ^ 2)
    (hm : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖im v‖ ^ 2 + ‖Dm v‖ ^ 2)
    (hcp : IsCompactOperator ip) (hcm : IsCompactOperator im)
    (hdp : DenseRange ip) (hdm : DenseRange im)
    (himi : Function.Injective im)
    (hpair : ∀ u v, inner ℂ (Dp u) (im v) = inner ℂ (ip u) (Dm v))
    (hweak : ∀ y : Hm, y ∈ Dp.rangeᗮ → ∃ v, im v = y)
    (hrp : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace ip Dp r,
      ∃ x, Cp.lift x = (u : Vp))
    (hrm : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace im Dm r,
      ∃ x, Cm.lift x = (u : Vm))
    (ep : HilbertBasis κp ℂ Hp) (em : HilbertBasis κm ℂ Hm) (t : ℝ≥0)
    (hs : Summable (fun j : EnergyEigenmode ip Dp hp =>
      Real.exp (-energyEigenrate ip Dp hp j * t))) :
    IsFredholm Dp ∧
      (∑' j, inner ℂ (ep j) (energyHeat ip Dp hp hcp hdp t (ep j))) -
      (∑' j, inner ℂ (em j) (energyHeat im Dm hm hcm hdm t (em j))) =
        (Dp.toLinearMap.index : ℂ) := by
  obtain ⟨Bp, hBp⟩ := exists_norm_bound_of_energy_coercive ip Dp hp
  obtain ⟨Bm, hBm⟩ := exists_norm_bound_of_energy_coercive im Dm hm
  have hFredholm := IndexTheory.Index.isFredholm_of_formal_pairing_compact_error
    Dp Dm ip im hcp hcm Bp Bm hBp hBm hdp himi hpair hweak
  refine ⟨hFredholm, ?_⟩
  have hh := energyHeat_supertrace_eq_smooth_kernel_difference ip Dp im Dm f g Cp Cm
    hp hm hcp hcm hdp hdm hrp hrm ep em t hs
  have hkp := (Cp.kernelEquiv (hrp 0 le_rfl)).finrank_eq
  have hkm := (Cm.kernelEquiv (hrm 0 le_rfl)).finrank_eq
  have hindex := IndexTheory.Index.index_eq_kernel_difference_of_formal_pairing
    Dp Dm ip im hFredholm hdp himi hpair hweak
  rw [hindex]
  push_cast
  simpa only [hkp, hkm] using hh

end Abstract

variable {Hmodel : Type*} [TopologicalSpace Hmodel]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) Hmodel} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Hmodel M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι κp κm : Type*} {C : SpinCCocycle4 I M ι}

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem originalDirac_heat_supertrace_eq_fredholm_index
    (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    {Vp Vm : Type*}
    [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
    [NormedAddCommGroup Vm] [InnerProductSpace ℂ Vm] [CompleteSpace Vm]
    (ip : Vp →L[ℂ] PositiveL2Space C g) (Dp : Vp →L[ℂ] NegativeL2Space C g)
    (im : Vm →L[ℂ] NegativeL2Space C g) (Dm : Vm →L[ℂ] PositiveL2Space C g)
    (lp : PositiveSmoothL2 C g →ₗ[ℂ] Vp) (lm : NegativeSmoothL2 C g →ₗ[ℂ] Vm)
    (hip : ∀ x, ip (lp x) = positiveSmoothEmbedding C g x)
    (him : ∀ x, im (lm x) = negativeSmoothEmbedding C g x)
    (hDp : ∀ x, Dp (lp x) =
      negativeSmoothEmbedding C g (smoothBundleDiracPlus A g q hmatch R x))
    (hDm : ∀ x, Dm (lm x) =
      positiveSmoothEmbedding C g (smoothBundleDiracMinus A g q hmatch R x))
    (hlp : DenseRange lp) (hlm : DenseRange lm)
    (hpair : ∀ u v, inner ℂ (Dp u) (im v) = inner ℂ (ip u) (Dm v))
    (hp : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖ip v‖ ^ 2 + ‖Dp v‖ ^ 2)
    (hm : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖im v‖ ^ 2 + ‖Dm v‖ ^ 2)
    (hcp : IsCompactOperator ip) (hcm : IsCompactOperator im)
    (himi : Function.Injective im)
    (hweak : ∀ y : NegativeL2Space C g, y ∈ Dp.rangeᗮ → ∃ v, im v = y)
    (hrp : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace ip Dp r,
      ∃ x, lp x = (u : Vp))
    (hrm : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace im Dm r,
      ∃ x, lm x = (u : Vm))
    (ep : HilbertBasis κp ℂ (PositiveL2Space C g))
    (em : HilbertBasis κm ℂ (NegativeL2Space C g)) (t : ℝ≥0)
    (hdp : DenseRange ip) (hdm : DenseRange im)
    (hs : Summable (fun j : EnergyEigenmode ip Dp hp =>
      Real.exp (-energyEigenrate ip Dp hp j * t))) :
    IsFredholm Dp ∧
      (∑' j, inner ℂ (ep j) (energyHeat ip Dp hp hcp hdp t (ep j))) -
        (∑' j, inner ℂ (em j) (energyHeat im Dm hm hcm hdm t (em j))) =
          (Dp.toLinearMap.index : ℂ) := by
  let fp : PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g :=
    smoothBundleDiracPlus A g q hmatch R
  let fm : NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g :=
    smoothBundleDiracMinus A g q hmatch R
  have hsp (x : PositiveSmoothL2 C g) (y : NegativeSmoothL2 C g) :
      inner ℂ (fp x) y = inner ℂ x (fm y) := by
    have he := hpair (lp x) (lm y)
    rw [hDp, him, hip, hDm] at he
    calc
      _ = inner ℂ ((negativeSmoothEmbedding C g) (fp x))
          ((negativeSmoothEmbedding C g) y) :=
        ((negativeSmoothEmbedding C g).inner_map_map (fp x) y).symm
      _ = inner ℂ ((positiveSmoothEmbedding C g) x)
          ((positiveSmoothEmbedding C g) (fm y)) := he
      _ = _ := (positiveSmoothEmbedding C g).inner_map_map x (fm y)
  let cp : SmoothEnergyCore (E := PositiveSmoothL2 C g)
      (E' := NegativeSmoothL2 C g) ip Dp fp fm := {
    lift := lp
    sourceEmbedding := positiveSmoothEmbedding C g
    targetEmbedding := negativeSmoothEmbedding C g
    inclusion_eq := fun x => hip x
    differential_eq := fun x => hDp x
    denseRange := hlp
    formal_pairing := by intro x y; exact hsp x y }
  let cm : SmoothEnergyCore (E := NegativeSmoothL2 C g)
      (E' := PositiveSmoothL2 C g) im Dm fm fp := {
    lift := lm
    sourceEmbedding := negativeSmoothEmbedding C g
    targetEmbedding := positiveSmoothEmbedding C g
    inclusion_eq := fun x => him x
    differential_eq := fun x => hDm x
    denseRange := hlm
    formal_pairing := by
      intro y x
      rw [← inner_conj_symm (fm y) x, ← hsp, inner_conj_symm] }
  exact heat_supertrace_eq_fredholm_index
    (Ep := PositiveSmoothL2 C g) (Em := NegativeSmoothL2 C g)
    ip Dp im Dm fp fm cp cm hp hm hcp hcm hdp hdm himi hpair hweak
    (by intro r hr u; exact hrp r hr u)
    (by intro r hr u; exact hrm r hr u) ep em t hs

#check @heat_supertrace_eq_fredholm_index
#print axioms heat_supertrace_eq_fredholm_index

#check @originalDirac_heat_supertrace_eq_fredholm_index
#print axioms originalDirac_heat_supertrace_eq_fredholm_index

end IndexTheory.SpinCIndex.ProIndexConsumer

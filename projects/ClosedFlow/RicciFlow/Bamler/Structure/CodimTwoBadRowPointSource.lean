/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowSource
import RicciFlow.Bamler.Structure.WorkingAssumption

/-! # A bad row re-pointed at any point is a closed unit source

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Aspt_working_ass` (line 4581) applied
at points of the bad rows of `Prop_eps_reg_codim_2`.

The working assumption `WorkingAssumptionStatement E Δ` quantifies over closed unit sources,
whose manifold is connected. A bad row `CodimTwoBadRowGen E n Y` carries no connectedness
field, but its manifold is connected: its heat kernel is strictly positive on a nondegenerate
slab (`CodimTwoBadRowGen.connectedSpace`, from `IsEvolvingHeatKernel.preconnectedSpace`). So
no restriction to the connected component of the pole is needed: the component is the whole
manifold, and the row itself, re-pointed at any point `x` and any time `s` of its kernel slab,
is a closed unit source with the row's own solution, domain and kernel
(`CodimTwoBadRowGen.pointSource`). Its curvature radius, entropy, splitting and staticity are
those of the row, definitionally (`pointSource_radius`, ...).

`CodimTwoBadRowGen.workingAssumption` is the working assumption read on bad rows: for every
entropy budget `Y'` there is `ε₀ > 0` such that every tolerance `ε ≤ ε₀`, every point `x`,
time `s ≤ T` and scale `r > 0` whose window `[s - ε⁻¹ r², s]` starts after the row's slab
start, with entropy `≥ -Y'` at scale `r` and one of the two alternatives, has
`r_Rm(x, s) ≥ ε r`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {Y : ℝ}

namespace CodimTwoBadRowGen

/-- **The bad row re-pointed at `x` and time `s`**, as a closed unit source with the row's own
domain, solution and kernel, and kernel slab `[T - tolerance⁻¹, s]`. -/
def pointSource (Z : CodimTwoBadRowGen.{u} E n Y) (x : Z.M) (s : ℝ)
    (hs : splittingStart Z.T Z.tolerance 1 < s) (hsT : s ≤ Z.T) :
    ClosedUnitRicciSource.{u} E where
  domain := Z.D
  data := { M := Z.M, basepoint := x, S := Z.S, isSolution := Z.isSolutionOn }
  compact := Z.compact
  connected := Z.connectedSpace
  interval := Z.interval
  regular := Z.regular
  kernel := Z.K
  kernelStart := splittingStart Z.T Z.tolerance 1
  time := s
  isKernel := Z.kernel _ _ hs ((Icc_subset_Icc le_rfl hsT).trans Z.window)

variable (Z : CodimTwoBadRowGen.{u} E n Y) (x : Z.M) (s : ℝ)
  (hs : splittingStart Z.T Z.tolerance 1 < s) (hsT : s ≤ Z.T)

@[simp] theorem pointSource_radius :
    (Z.pointSource x s hs hsT).radius = curvatureRadius Z.S x s := rfl

@[simp] theorem pointSource_time : (Z.pointSource x s hs hsT).time = s := rfl

@[simp] theorem pointSource_kernelStart :
    (Z.pointSource x s hs hsT).kernelStart = splittingStart Z.T Z.tolerance 1 := rfl

theorem pointSource_kernel : (Z.pointSource x s hs hsT).kernel = Z.K := rfl

theorem pointSource_domain : (Z.pointSource x s hs hsT).domain = Z.D := rfl

theorem pointSource_basepoint : (Z.pointSource x s hs hsT).data.basepoint = x := rfl

/-- The entropy of the re-pointed row is the row's entropy at `x`. -/
theorem pointSource_entropy (τ : ℝ) :
    pointedNashEntropy (Z.pointSource x s hs hsT).data.S.base.metric
        (Z.pointSource x s hs hsT).kernel τ (Z.pointSource x s hs hsT).time
        (Z.pointSource x s hs hsT).data.basepoint =
      pointedNashEntropy Z.S.base.metric Z.K τ s x := rfl

/-- Strong splitting of the re-pointed row is strong splitting of the row at `x`. -/
theorem pointSource_isStronglySplit_iff (ε r : ℝ) (k : ℤ) :
    IsStronglySplit (Z.pointSource x s hs hsT).data.S.base.metric
        (Z.pointSource x s hs hsT).kernel (Z.pointSource x s hs hsT).time ε r
        (Z.pointSource x s hs hsT).data.basepoint k ↔
      IsStronglySplit Z.S.base.metric Z.K s ε r x k := Iff.rfl

/-- Scale-normalized staticity of the re-pointed row is that of the row at `x`. -/
theorem pointSource_isScaleNormalizedAlmostStatic_iff (ε r : ℝ) :
    IsScaleNormalizedAlmostStatic (Z.pointSource x s hs hsT).data.S
        (Z.pointSource x s hs hsT).kernel (Z.pointSource x s hs hsT).time ε r
        (Z.pointSource x s hs hsT).data.basepoint ↔
      IsScaleNormalizedAlmostStatic Z.S Z.K s ε r x := Iff.rfl

end CodimTwoBadRowGen

/-- **The working assumption on bad rows.** -/
theorem CodimTwoBadRowGen.workingAssumption {Δ : ℕ}
    (hWA : WorkingAssumptionStatement.{u} E Δ) (Y' : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ (Z : CodimTwoBadRowGen.{u} E n Y) (x : Z.M)
      (s r : ℝ), 0 < r → s ≤ Z.T →
      splittingStart Z.T Z.tolerance 1 ≤ splittingStart s ε r →
      -Y' ≤ pointedNashEntropy Z.S.base.metric Z.K (s - r ^ 2) s x →
      (IsStronglySplit Z.S.base.metric Z.K s ε r x ((Module.finrank ℝ E : ℤ) + 3 - Δ) ∨
        (IsScaleNormalizedAlmostStatic Z.S Z.K s ε r x ∧
          IsStronglySplit Z.S.base.metric Z.K s ε r x ((Module.finrank ℝ E : ℤ) + 1 - Δ))) →
      ENNReal.ofReal (ε * r) ≤ curvatureRadius Z.S x s := by
  obtain ⟨ε₀, hε₀, hW⟩ := hWA Y'
  refine ⟨ε₀, hε₀, fun ε hε Z x s r hr hsT hstart hN halt => ?_⟩
  have hlt : splittingStart s ε r < s := by
    simp only [splittingStart]
    have : 0 < ε⁻¹ * r ^ 2 := by have := hε.1; positivity
    linarith
  have hs : splittingStart Z.T Z.tolerance 1 < s := hstart.trans_lt hlt
  have hwin : Icc (splittingStart s ε r) s ⊆ Z.D.carrier :=
    (Icc_subset_Icc hstart hsT).trans Z.window
  exact hW ε hε (Z.pointSource x s hs hsT) r hr hstart hwin hN halt

end RicciFlow.Bamler.Structure

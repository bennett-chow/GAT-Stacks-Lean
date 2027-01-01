/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentFrameCoordinateDerivative
public import Smoothability.Topology.TangentSpinConnectionComplex
public import Smoothability.Topology.TangentSymbolSmooth
public import Smoothability.Topology.TangentSymbolAlgebra
public import Smoothability.LinearAlgebra.SpinDifferentialSymbol

/-! # Compatibility of the original spin and tangent connections with Clifford action -/

public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "V" => Fin 4 → ℝ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

/-- The actual spinor connection chart uses the SAME original metric frame
coordinates for its original positive Clifford symbol. -/
theorem spinorConnectionChart_symbol (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (v : TangentSpace I x)
    (ψ : s.spinorCore.Fiber x) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ x (s.tangentSymbolFiber x v ψ) =
      symbol (fun i => s.metric.inner x (s.smoothFrameLiftCover.frameColumn a i x) v) *ᵥ
        ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x ψ) := by
  let c := s.smoothFrameLiftCover
  have h := congrArg Prod.snd (s.tangentSymbolFiber_sectionChart (c.cover a)
    (c.localSection a) (c.localSection_proj a) ⟨x, hx⟩ v ψ)
  have hcoords : (s.projectedFrameAt (c.localSection a ⟨x, hx⟩) x
      (c.localSection_proj a ⟨x, hx⟩)).symm v =
        fun i => s.metric.inner x (c.frameColumn a i x) v := by
    funext i
    rw [bilin_positiveCliffordFrame_inverse_coordinate
      (s.metric.inner x).toBilinForm (s.metric.symm x), ← c.frameColumn_on a i x hx]
    rfl
  rw [hcoords] at h
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx]
  exact h

private theorem connection_chart_differentiable (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x) :
    MDifferentiableAt I 𝓘(ℝ, S)
      (fun y => (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (ψ y)) x := by
  let e := s.spinorConnectionChart a
  apply ((e.mdifferentiableAt_section_iff I ψ hx).mp hψ).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hy (ψ y)

/-- Differentiability of the original symbol product is derived from the two
original differentiable sections, without a new product regularity hypothesis. -/
theorem mdifferentiableAt_tangentSymbol_apply (x : M) (Y : ∀ y, TangentSpace I y)
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => Bundle.TotalSpace.mk' F y (Y y)) x)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (s.tangentSymbolFiber y (Y y) (ψ y))) x := by
  let e := s.spinorConnectionChart x
  have hx := s.smoothFrameLiftCover.mem_cover x
  let w : M → V := fun y i => s.metric.inner y (s.smoothFrameLiftCover.frameColumn x i y) (Y y)
  let q := fun y => e.continuousLinearMapAt ℝ y (ψ y)
  have hw : MDifferentiableAt I 𝓘(ℝ, V) w x :=
    s.smoothFrameLiftCover.mdifferentiableAt_frameCoordinates x x hx Y hY
  have hq : MDifferentiableAt I 𝓘(ℝ, S) q x := s.connection_chart_differentiable x x hx ψ hψ
  have hp : MDifferentiableAt I 𝓘(ℝ, S) (fun y => symbol (w y) *ᵥ q y) x :=
    (symbolRealContinuousLinearMap.mdifferentiableAt.comp x hw).clm_apply hq
  apply (e.mdifferentiableAt_section_iff I _ hx).mpr
  apply hp.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    e hy (s.tangentSymbolFiber y (Y y) (ψ y))).symm.trans
      (s.spinorConnectionChart_symbol x y hy (Y y) (ψ y))

private theorem spinConnection_coordinates (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x) (v : TangentSpace I x) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ x (s.spinConnection ψ x v) =
      mvfderiv I (fun y => (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (ψ y)) x v +
        s.smoothFrameLiftCover.spinConnectionLocal a x hx v
          ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x (ψ x)) := by
  rw [s.spinConnection_eq_inChart a x hx ψ hψ, s.spinConnectionInChart_apply a x hx ψ hψ v,
    Bundle.Trivialization.continuousLinearMapAt_symmL _ hx]

/-- The SAME original spin connection differentiates original positive Clifford
multiplication using exactly the original tangent Levi-Civita connection. -/
theorem spinConnection_tangentSymbol (x : M) (Y : ∀ y, TangentSpace I y)
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => Bundle.TotalSpace.mk' F y (Y y)) x)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x) (v : TangentSpace I x) :
    s.spinConnection (fun y => s.tangentSymbolFiber y (Y y) (ψ y)) x v =
      s.tangentSymbolFiber x (s.tangentMetricConnection Y x v) (ψ x) +
        s.tangentSymbolFiber x (Y x) (s.spinConnection ψ x v) := by
  let c := s.smoothFrameLiftCover
  let e := s.spinorConnectionChart x
  have hx := c.mem_cover x
  let w : M → V := fun y i => s.metric.inner y (c.frameColumn x i y) (Y y)
  let q := fun y => e.continuousLinearMapAt ℝ y (ψ y)
  let qB := fun y => e.continuousLinearMapAt ℝ y (s.tangentSymbolFiber y (Y y) (ψ y))
  have hw : MDifferentiableAt I 𝓘(ℝ, V) w x :=
    c.mdifferentiableAt_frameCoordinates x x hx Y hY
  have hq : MDifferentiableAt I 𝓘(ℝ, S) q x := s.connection_chart_differentiable x x hx ψ hψ
  have hBψ := s.mdifferentiableAt_tangentSymbol_apply x Y ψ hY hψ
  have heq : qB =ᶠ[𝓝 x] fun y => symbol (w y) *ᵥ q y := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact s.spinorConnectionChart_symbol x y hy (Y y) (ψ y)
  have hd : mvfderiv I qB x v =
      symbol (mvfderiv I w x v) *ᵥ q x + symbol (w x) *ᵥ (mvfderiv I q x v) := by
    have h := heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, S))
    have he : mvfderiv I qB x v = mvfderiv I (fun y => symbol (w y) *ᵥ q y) x v := by
      simp only [mvfderiv, h]
      rfl
    exact he.trans (mvfderiv_symbol_apply hw hq v)
  have hΓ : c.spinConnectionLocal x x hx v (symbol (w x) *ᵥ q x) =
      symbol (c.frameConnectionMatrix x x v *ᵥ w x) *ᵥ q x +
        symbol (w x) *ᵥ (c.spinConnectionLocal x x hx v (q x)) :=
    sub_eq_iff_eq_add.mp
      (spinLinearRepresentationDifferential_symbol (c.frameConnectionSkew x x hx v) (w x) (q x))
  have hnabla := c.frameCoordinates_tangentMetricConnection x x hx Y hY v
  have hQinj : Function.Injective (e.continuousLinearMapAt ℝ x) :=
    Function.LeftInverse.injective (e.symmL_continuousLinearMapAt hx)
  apply hQinj
  rw [map_add]
  rw [s.spinConnection_coordinates x x hx _ hBψ v,
    s.spinorConnectionChart_symbol x x hx (s.tangentMetricConnection Y x v) (ψ x),
    s.spinorConnectionChart_symbol x x hx (Y x) (s.spinConnection ψ x v),
    s.spinConnection_coordinates x x hx ψ hψ v]
  change mvfderiv I qB x v + c.spinConnectionLocal x x hx v (qB x) =
    symbol (fun i => s.metric.inner x (c.frameColumn x i x)
      (s.tangentMetricConnection Y x v)) *ᵥ q x +
        symbol (w x) *ᵥ (mvfderiv I q x v + c.spinConnectionLocal x x hx v (q x))
  rw [hd, heq.eq_of_nhds, hΓ, hnabla, map_add, Matrix.add_mulVec, Matrix.mulVec_add]
  abel

/-- The original negative Clifford convention has the same geometric Leibniz
law, by the proved complex linearity of the SAME spin connection. -/
theorem spinConnection_tangentClifford (x : M) (Y : ∀ y, TangentSpace I y)
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => Bundle.TotalSpace.mk' F y (Y y)) x)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x) (v : TangentSpace I x) :
    s.spinConnection (fun y => s.tangentCliffordFiber y (Y y) (ψ y)) x v =
      s.tangentCliffordFiber x (s.tangentMetricConnection Y x v) (ψ x) +
        s.tangentCliffordFiber x (Y x) (s.spinConnection ψ x v) := by
  change s.spinConnection (fun y => (-Complex.I) • s.tangentSymbolFiber y (Y y) (ψ y)) x v =
    (-Complex.I) • s.tangentSymbolFiber x (s.tangentMetricConnection Y x v) (ψ x) +
      (-Complex.I) • s.tangentSymbolFiber x (Y x) (s.spinConnection ψ x v)
  rw [s.spinConnection_complex_smul x _ (s.mdifferentiableAt_tangentSymbol_apply x Y ψ hY hψ),
    s.spinConnection_tangentSymbol x Y ψ hY hψ v, smul_add]

end Smoothability.TangentSpinLift

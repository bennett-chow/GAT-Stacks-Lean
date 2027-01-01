/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlocalorder
import OriginalDiscMarkingPointenlargeSources

/-! # Local metric comparison through omitted smooth centers -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution uPt uTar uModel uGrad

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- Local metric comparison through omitted smooth centers. -/
def nativeDiscIsoMarkingPointlocalorderContract : Prop :=
  nativeDiscIsoMarkingPointenlargeContract.{uChart, uResolution, uPt, uTar, uModel} ∧
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (B : Form F V 2)
    (ν : ℝ → C^∞⟮𝓘(ℝ, F), V; ℝ⟯) (T τ N : ℝ) (D : V → ℝ),
    τ ∈ Ioo 0 T → 0 < N → (∀ y, 0 < D y) →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (h t)) →
    (∀ t ∈ Ioo 0 T, ∀ y, ν t y = 2 * Real.log (N * chartDensity (h t) y y / D y)) →
    ∀ {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
      [T2Space U] [SigmaCompactSpace U]
      (i : U → V) (hi : nativeDiscPointForward F i), DenseRange i →
    ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U) (b : SmoothRiemannianMetric 𝓘(ℝ, F) U)
      (W : U → ℝ), nativeDiscPointTransport i h g → (∀ x, 0 < W x) →
      (∀ t ∈ Ioo 0 T, ∀ x, ν t (i x) = 2 * Real.log (riemannianVolumeDensity b (g t) x / W x)) →
      let B₁ := DifferentialForm.pullback i (SchwarzPotential.contMDiff_real_of_complex hi.1) B
      (∀ s ∈ Ioo 0 T, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Ico s T, ∀ x,
        riemannianVolumeDensity b (g t) x ≤ C * W x ∧
        ∀ v : TangentSpace 𝓘(ℝ, F) x, c * B₁ x ![v, J x v] ≤ (g t).inner x v v) →
      nativeDiscPointLocalOrder h B T τ

open DifferentialGeometry.Topology.Manifold

/-- Pull the horizontal comparison back through the invertible differential.
Only the dense open needs the weighted upper estimate. On the restored
carrier use the compact lower form and the physical determinant instead. -/
theorem native_disc_iso_marking_pointlocalorder :
    nativeDiscIsoMarkingPointlocalorderContract := by
  refine ⟨native_disc_iso_marking_pointenlarge, ?_⟩
  intro F _ _ _ V _ _ _ _ _ h B ν T τ N D hτ hN hD hk he U _ _ _ _ _ i hi hd g b W
    hg hw hv B₁ hh
  obtain ⟨hc, O, f, _, hf⟩ := hi
  let e : U ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ O :=
    ⟨f.toEquiv, SchwarzPotential.contMDiff_real_of_complex f.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex f.symm.contMDiff⟩
  have hj : i = (Subtype.val : O → V) ∘ e := (funext hf).symm
  have hi' : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i := by
    rw [hj]
    intro x
    exact (e.isLocalDiffeomorph x).comp 𝓘(ℝ, F) V (isLocalDiffeomorph_subtype_val O (e x))
  have hdense (s) (hs : s ∈ Ioo 0 T) :
      ∃ c A : ℝ, 0 < c ∧ ∀ t ∈ Ico s T, ∀ x, ν t (i x) ≤ A ∧
        ∀ v : TangentSpace 𝓘(ℝ, F) (i x),
          c * B (i x) ![v, J (i x) v] ≤ (h t).inner (i x) v v := by
    obtain ⟨c, C, hpos, _, hcomp⟩ := hh s hs
    refine ⟨c, 2 * Real.log C, hpos, ?_⟩
    intro t ht x
    obtain ⟨hvol, hl⟩ := hcomp t ht x
    constructor
    · rw [hv t ⟨hs.1.trans_le ht.1, ht.2⟩]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log
        (div_pos (riemannianVolumeDensity_pos _ _ _) (hw x))
        ((div_le_iff₀ (hw x)).mpr hvol)) (by norm_num)
    intro v
    let L := hi'.mfderivToContinuousLinearEquiv (by simp) x
    have hL : (L : TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) (i x)) =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x := hi'.mfderivToContinuousLinearEquiv_coe (by simp) x
    have heq : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x (L.symm v) = v := by
      rw [← hL]
      exact L.apply_symm_apply v
    have ha := hl (L.symm v)
    have hp :
        B₁ x ![L.symm v, J x (L.symm v)] = B (i x) ![v, J (i x) v] := by
      dsimp only [B₁]
      rw [DifferentialForm.pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      apply congrArg (B (i x))
      funext a
      fin_cases a
      · exact heq
      · exact (canonicalRealTangentJ_mfderiv (hc.mdifferentiable (by simp) x) _).trans
          (congrArg (J (i x)) heq)
    rw [hp, hg t, heq] at ha
    exact ha
  intro s hs K hK hpos
  obtain ⟨c, hc', hlow, hvol⟩ :=
    native_disc_marking_pointlocalorder h B ν T τ N D hτ hN hD hk he i hd hdense s hs
  obtain ⟨C, hC, hceil⟩ := hvol K hK
  obtain ⟨d, hd', hd₁⟩ := native_disc_compact_twist (h τ) B K hK hpos
  let L := (Module.finrank ℝ F : ℝ) * C ^ 2 / (c * d) ^ (Module.finrank ℝ F - 1)
  have hl := mul_pos hc' hd'
  refine ⟨c * d, max 1 L, hl, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro t ht x hx v
  have h₁ (w : TangentSpace 𝓘(ℝ, F) x) :
      c * d * (h τ).inner x w w ≤ (h t).inner x w w := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hd₁ x hx w) hc'.le).trans (hlow t ht x w)
  refine ⟨h₁ v, (native_disc_metric_ceiling (h τ) (h t) x _ _ hl hC h₁ (hceil t ht x hx) v).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)⟩
  by_cases hv' : v = 0
  · simp [hv']
  exact ((h τ).pos x v hv').le

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointlocalorder))

end DifferentialGeometry.PDE.RicciFlow
end

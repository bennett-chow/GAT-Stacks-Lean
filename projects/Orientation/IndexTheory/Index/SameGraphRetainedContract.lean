import IndexTheory.Index.SameGraphRadiusContract
import IndexTheory.Index.ZeroSetCircleExcision
import IndexTheory.Index.ExcisionPhysicalNonzero
import IndexTheory.Index.ReducibleRadialCharts
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SameGraphRetainedContract
open Set Metric Topology
open SplitSubmersionLevelSet EquivariantImplicitGraph EquivariantRadialRegularity
open EquivariantRadiusPhaseChart EquivariantExcisionGraph EquivariantRadialLink
open ZeroSetCircleExcision LocalGraphExcision
open scoped ContDiff

variable {A E F W : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]

/-- The exact same local graph additionally carries compactness, the entire
quotient frontier, freeness and a positive spinor norm lower bound. -/
def Witness (f : A × E → F) (s : Set (A × E)) (R : F →L[ℝ] A × E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* (A × E) ≃ₗᵢ[ℝ] (A × E)) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x)=V z (f x)) (ε δ : ℝ)
    (φ : (fderiv ℝ f 0).ker → A × E) : Prop :=
    letI := zeroAction f U V heq
    let P := kernelProjection (fderiv ℝ f 0) R hR
    ContDiffOn ℝ ∞ φ (ball 0 ε) ∧ φ 0=0 ∧
      (∀ v ∈ ball 0 ε, φ v ∈ s ∧ φ v ∈ ball 0 δ ∧ f (φ v)=0 ∧ P (φ v)=v) ∧
      (∀ x ∈ ball 0 δ, f x=0 → φ (P x)=x) ∧
      (∀ r : ℝ, 0<r → r<ε →
        IsOpen (LocalGraphExcision.zeroBall f P δ r) ∧
        frontier (LocalGraphExcision.exterior f P δ r)=
          {x : {x : A × E // f x=0} | x.val ∈ ball 0 δ ∧ ‖P x.val‖=r} ∧
        (IsCompact {x | f x=0} → IsCompact (LocalGraphExcision.exterior f P δ r)) ∧
        Nonempty (Quotient (ambientOrbitSetoid U (radialLink f P δ r)) ≃ₜ
          Projectivization ℂ W)) ∧
      (∀ v ∈ ball 0 ε, v≠0 → ∀ ℓ : E →L[ℂ] ℂ, 0<(ℓ (φ v).2).re →
        let J := radiusPhaseEquation f ℓ P (‖v‖^2)
        let D := fderiv ℝ J (φ v)
        ∃ S : ((F × ℝ) × ℝ) →L[ℝ] A × E,
        ∃ hS : D.comp S=ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ),
        ∃ e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)),
          (e : (A × E) → D.ker × ((F × ℝ) × ℝ))=coordinateMap D S hS J ∧
          φ v ∈ e.source ∧ e.source ⊆ {x | x ∈ s ∧ 0<(ℓ x.2).re} ∧
          ContDiffOn ℝ ∞ e.symm e.target) ∧
      (∀ r : ℝ, 0<r → r<ε →
        IsCompact (exterior f P δ r) ∧
        IsCompact (Quotient.mk (MulAction.orbitRel Circle {x : A × E // f x=0}) ''
          exterior f P δ r) ∧
        Nonempty (frontier
          (Quotient.mk (MulAction.orbitRel Circle {x : A × E // f x=0}) ''
            exterior f P δ r) ≃ₜ Projectivization ℂ W) ∧
        (∀ x ∈ exterior f P δ r, x.val.2≠0) ∧
        (∀ (z : Circle) (x : {x : A × E // f x=0}),
          x ∈ exterior f P δ r → z • x=x → z=1) ∧
        (∃ b : ℝ, 0<b ∧ ∀ x ∈ exterior f P δ r, b≤‖x.val.2‖))

/-- Existence of one explicit retained graph witness. -/
def Data (f : A × E → F) (s : Set (A × E)) (R : F →L[ℝ] A × E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* (A × E) ≃ₗᵢ[ℝ] (A × E)) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x)=V z (f x)) : Prop :=
    ∃ ε : ℝ, 0<ε ∧ ∃ δ : ℝ, 0<δ ∧ ∃ φ : (fderiv ℝ f 0).ker → A × E,
      Witness (W := W) f s R hR U V heq ε δ φ

omit [CompleteSpace A] [CompleteSpace E] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] in
/-- Forgetting the added retained-region information recovers the original
shared graph package, with the identical witnesses. -/
theorem radius_data
    {f : A × E → F} {s : Set (A × E)} {R : F →L[ℝ] A × E}
    {hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F}
    {U : Circle →* (A × E) ≃ₗᵢ[ℝ] (A × E)} {V : Circle →* F ≃ₗᵢ[ℝ] F}
    {heq : ∀ z x, f (U z x)=V z (f x)}
    (h : Data (W := W) f s R hR U V heq) :
    SameGraphRadiusContract.Data (W := W) f s R hR U := by
  obtain ⟨ε,hε,δ,hδ,φ,hs,h0,hval,hrec,hlocal,hcharts,hretained⟩ := h
  exact ⟨ε,hε,δ,hδ,φ,hs,h0,hval,hrec,hlocal,hcharts⟩
end IndexTheory.Index.SameGraphRetainedContract
#lint- only unusedArguments simpNF synTaut

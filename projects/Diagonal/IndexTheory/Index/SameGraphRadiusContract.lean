import IndexTheory.Index.SameGraphRadiusExcision
import IndexTheory.Index.ReducibleRadialCharts
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SameGraphRadiusContract
open Set Metric Topology
open SplitSubmersionLevelSet EquivariantImplicitGraph EquivariantRadialRegularity
open EquivariantRadiusPhaseChart EquivariantExcisionGraph EquivariantRadialLink
open scoped ContDiff

variable {A E F W : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]

/-- Shared proposition retaining ONE graph, its exact entire frontier and its
actual local radius charts; this keeps dependent projection binders explicit. -/
def Data (f : A × E → F) (s : Set (A × E)) (R : F →L[ℝ] A × E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* (A × E) ≃ₗᵢ[ℝ] (A × E)) : Prop :=
    let D0 := fderiv ℝ f 0
    let P := kernelProjection D0 R hR
    ∃ ε : ℝ, 0<ε ∧ ∃ δ : ℝ, 0<δ ∧ ∃ φ : D0.ker → A × E,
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
          ContDiffOn ℝ ∞ e.symm e.target)

theorem exists_data
    {f : A × E → F} {s : Set (A × E)} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (h0 : (0 : A × E) ∈ s) (hf0 : f 0=0)
    (R : F →L[ℝ] A × E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* (A × E) ≃ₗᵢ[ℝ] (A × E)) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (hU : ∀ (z : Circle) x, U z x=(x.1,(z : ℂ) • x.2))
    (heq : ∀ z x, f (U z x)=V z (f x))
    (hReq : ∀ z y, R (V z y)=U z (R y))
    (eK : W ≃ₗᵢ[ℝ] (fderiv ℝ f 0).ker)
    (hweight : ∀ (z : Circle) (v : W), (eK (z • v) : A × E)=U z (eK v)) : Data (W := W) f s R hR U :=
  SameGraphRadiusExcision.exists_same_graph_radius_excision hs hf h0 hf0 R hR U V hU heq hReq eK hweight
end IndexTheory.Index.SameGraphRadiusContract
#lint- only unusedArguments simpNF synTaut

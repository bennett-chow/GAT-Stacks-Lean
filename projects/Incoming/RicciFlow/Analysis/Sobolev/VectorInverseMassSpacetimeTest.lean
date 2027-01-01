/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorInverseMassDerivative
import RicciFlow.Analysis.Sobolev.NativeWeightedTimeActions

/-! # Actual inverse-mass tests with spacetime scalar factors -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Actual spacetime tests, their native time H1 path and completed moving mass identities. -/
def vectorInverseMassSpacetimeTestContract
    (S : SolutionOn (I := I) (M := M) D) (q : SmoothRiemannianMetric I M)
    {c T C KR KS : ℝ} (hT : 0 < T)
    (hb : ∀ r ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric r) C)
    (hR : ∀ r ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric r) x v v| ≤ KR * (S.family.metric r).inner x v v)
    (hSc : ∀ r ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric r) x| ≤ KS) :
    Prop :=
  ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := M),
    ∃ W : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M),
    ∃ V : Icc (0 : ℝ) T → compactlySupportedSmoothTangentSections (I := I) (M := M),
      (∀ r x, (W r).val x = Pro.MovingMass.vecCoefficient
        (S.family.metric (c - r)) q x (X.val x)) ∧
      (∀ r, tsupport ((W r).val : ∀ x, TangentSpace I x) =
        tsupport (X.val : ∀ x, TangentSpace I x)) ∧
      (∀ t x, (V t).val x = deriv (fun r => (W r).val x) t) ∧
      ∀ (J : Set ℝ), IsOpen J →
        ∀ (φ : ℝ × M → ℝ),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)) →
          ∀ K : Set M, IsCompact K →
            (∀ r ∈ J, tsupport (fun x => φ (r, x)) ⊆ K) → Icc (0 : ℝ) T ⊆ J →
              let θ := fun p : ℝ × M => deriv (fun r => φ (r, p.2)) p.1
              ∃ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ) ∞ (fun x => φ (t, x)),
              ∃ hd : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ) ∞ (fun x => θ (t, x)),
                let U := fun t : Icc (0 : ℝ) T =>
                  compactTangentMul (fun x => φ (t, x)) (hs t) (W t)
                let Vφ := fun t : Icc (0 : ℝ) T =>
                  compactTangentMul (fun x => θ (t, x)) (hd t) (W t) +
                    compactTangentMul (fun x => φ (t, x)) (hs t) (V t)
                (∃! ζ : timeH1 (TensorH1Compl q 1 0) T,
                  ζ.initial = compactVectorToH1 q (U ⟨0, le_rfl, hT.le⟩) ∧
                  (∀ t : Icc (0 : ℝ) T, ζ.toFun t = compactVectorToH1 q (U t)) ∧
                  (ζ.deriv =ᵐ[timeMeasure T] fun r =>
                    compactVectorToH1 q (Vφ (projIcc 0 T hT.le r)))) ∧
                ∀ (t : Icc (0 : ℝ) T) (a : TensorL2 1 0 q),
                  let p : Icc (c - T) c :=
                    ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
                  (vectorL2FamilyMass q S.family.metric hb p a (compactVectorToL2 q (U t)) =
                    ⟪a, compactVectorToL2 q
                      (compactTangentMul (fun x => φ (t, x)) (hs t) X)⟫_ℝ) ∧
                  vectorL2FamilyMass q S.family.metric hb p a (compactVectorToL2 q (Vφ t)) =
                    ⟪a, compactVectorToL2 q
                      (compactTangentMul (fun x => θ (t, x)) (hd t) X)⟫_ℝ -
                    vectorL2FamilyMassRate q S.family.metric hb hR hSc p a
                      (compactVectorToL2 q (U t))

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

open private coefficientCore inverse_mass_pair from
  RicciFlow.Analysis.Sobolev.VectorInverseMassTimeTest

omit [I.Boundaryless] in
private lemma product_mass_pair (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ r ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g r) C)
    (t : K) (X W : Core (I := I) (M := M))
    (hW : ∀ x, W.val x = Pro.MovingMass.vecCoefficient (g t) q x (X.val x))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (a : TensorL2 1 0 q) :
    vectorL2FamilyMass q g hb t a
      (compactVectorToL2 q (compactTangentMul φ hφ W)) =
      ⟪a, compactVectorToL2 q (compactTangentMul φ hφ X)⟫_ℝ := by
  have he : compactTangentMul φ hφ W = coefficientCore (g t) q
      (compactTangentMul φ hφ X) := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    change φ x • W.val x = Pro.MovingMass.vecCoefficient (g t) q x (φ x • X.val x)
    rw [hW]
    exact ((Pro.MovingMass.vecCoefficientEquiv (g t) q x).map_smul (φ x) (X.val x)).symm
  rw [he]
  exact inverse_mass_pair q g hb t (compactTangentMul φ hφ X) a

private lemma product_mass_rate
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {c T C KR KS : ℝ}
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ r ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric r) C)
    (hR : ∀ r ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric r) x v v| ≤ KR * (S.family.metric r).inner x v v)
    (hSc : ∀ r ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric r) x| ≤ KS)
    (X : Core (I := I) (M := M)) (W : ℝ → Core (I := I) (M := M))
    (V : Icc (0 : ℝ) T → Core (I := I) (M := M))
    (hW : ∀ r x, (W r).val x =
      Pro.MovingMass.vecCoefficient (S.family.metric (c - r)) q x (X.val x))
    (hV : ∀ t x, (V t).val x = deriv (fun r => (W r).val x) t)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (t : Icc (0 : ℝ) T) (a : TensorL2 1 0 q) :
    let p : Icc (c - T) c :=
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    vectorL2FamilyMass q S.family.metric hb p a
      (compactVectorToL2 q (compactTangentMul φ hφ (V t))) =
      -vectorL2FamilyMassRate q S.family.metric hb hR hSc p a
        (compactVectorToL2 q (compactTangentMul φ hφ (W t))) := by
  apply vector_inverse_mass_test_rate S hS q hKD hb hR hSc
    (compactTangentMul φ hφ X) (fun r => compactTangentMul φ hφ (W r))
    (fun r => compactTangentMul φ hφ (V r))
  · intro r x
    change φ x • (W r).val x =
      Pro.MovingMass.vecCoefficient (S.family.metric (c - r)) q x (φ x • X.val x)
    rw [hW]
    exact ((Pro.MovingMass.vecCoefficientEquiv (S.family.metric (c - r)) q x).map_smul
      (φ x) (X.val x)).symm
  · intro r x
    change φ x • (V r).val x = deriv (fun s => φ x • (W s).val x) r
    rw [hV]
    exact (deriv_fun_const_smul_field (𝕜 := ℝ) (x := (r : ℝ))
      (φ x) (fun s => (W s).val x)).symm

/-- Produce actual spacetime inverse-mass tests and their completed physical mass derivatives. -/
theorem exists_vectorInverseMass_spacetime_test
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {c T C KR KS : ℝ} (hT : 0 < T)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ r ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric r) C)
    (hR : ∀ r ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric r) x v v| ≤ KR * (S.family.metric r).inner x v v)
    (hSc : ∀ r ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric r) x| ≤ KS) :
    vectorInverseMassSpacetimeTestContract S q hT hb hR hSc := by
  intro X
  obtain ⟨W, hW, hWs, htime, _hpair⟩ :=
    exists_vectorInverseMass_time_test q S.family.metric hS.smoothMetric hT hKD hb X
  obtain ⟨V, hV, z, hz, _hu⟩ := htime
  refine ⟨W, V, hW, hWs, hV, ?_⟩
  intro J hJ φ hφ K hK hsupp hTJ θ
  obtain ⟨A, B, Cφ, Dφ, hA, hB, hC, hD, hs, hd, ha, hbφ, hcφ, hdφ,
    TW, _TD, hTW, _hTD⟩ := exists_native_weighted_time_actions q hJ hφ hK hsupp hT hTJ
  refine ⟨hs, hd, ?_⟩
  intro U Vφ
  constructor
  · have hi : (TW z).initial = compactVectorToH1 q (U ⟨0, le_rfl, hT.le⟩) := by
      rw [(hTW z).1, hz.1]
      exact vectorH1Mul_core q _ _ A B hA hB _ _ (W 0)
    have hp (t : Icc (0 : ℝ) T) : (TW z).toFun t = compactVectorToH1 q (U t) := by
      rw [(hTW z).2.1 t t.property, hz.2.1 t]
      exact vectorH1Mul_core q _ _ A B hA hB _ _ (W t)
    have hder : (TW z).deriv =ᵐ[timeMeasure T] fun r =>
        compactVectorToH1 q (Vφ (projIcc 0 T hT.le r)) := by
      filter_upwards [(hTW z).2.2, hz.2.2, ae_restrict_mem measurableSet_Icc]
        with r hr hdr hrT
      rw [hr, hdr, hz.2.1 ⟨r, hrT⟩]
      simp only [projIcc_of_mem hT.le hrT]
      exact (congrArg₂ (fun a b : TensorH1Compl q 1 0 => a + b)
        (vectorH1Mul_core q _ (hd ⟨r, hrT⟩) Cφ Dφ hC hD
          (hcφ ⟨r, hrT⟩) (hdφ ⟨r, hrT⟩) (W r))
        (vectorH1Mul_core q _ (hs ⟨r, hrT⟩) A B hA hB
          (ha ⟨r, hrT⟩) (hbφ ⟨r, hrT⟩) (V ⟨r, hrT⟩))).trans
        (map_add (compactVectorToH1 q) _ _).symm
    refine ⟨TW z, ⟨hi, hp, hder⟩, ?_⟩
    intro y hy
    exact timeH1.ext (hy.1.trans hi.symm) (Lp.ext (hy.2.2.trans hder.symm))
  · intro t a p
    refine ⟨product_mass_pair q S.family.metric hb p X (W t) (hW t) _ (hs t) a, ?_⟩
    change vectorL2FamilyMass q S.family.metric hb p a
      (compactVectorToL2 q (compactTangentMul (fun x => θ (t, x)) (hd t) (W t) +
        compactTangentMul (fun x => φ (t, x)) (hs t) (V t))) = _
    rw [map_add, map_add, product_mass_pair q S.family.metric hb p X (W t) (hW t),
      product_mass_rate S hS q hKD hb hR hSc X W V hW hV]
    rfl

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end

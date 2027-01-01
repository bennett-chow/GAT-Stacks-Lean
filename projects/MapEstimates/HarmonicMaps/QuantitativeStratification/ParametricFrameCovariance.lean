/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.ParametricWeakDifferential
import HarmonicMaps.QuantitativeStratification.SymmetryIsometry
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Orthogonal covariance of an actual parametric Sobolev witness

Precomposition uses the supplied chart and its original weak gradients. The
geometric derivative pairing is asserted on the source of that same chart.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Reframe the supplied parametric witness. The maps and gradients are tied to
actual precomposition, and both score and quantitative symmetry are preserved. -/
theorem exists_parametric_memH1_frame_covariance
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (Q : E ≃ₗᵢ[ℝ] E) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      (∀ z, Φ z = Ψ (Q z)) ∧ (∀ q, Φ.symm q = Q.symm (Ψ.symm q)) ∧
      Φ.source = Q ⁻¹' Ψ.source ∧ Φ.target = Ψ.target ∧
      ∀ {n : ℕ} {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
        {G : Fin n → (x : M) → TangentSpace I x}
        (hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source),
        (∀ a z i, (hv a).weakGrad z i = g.inner (Ψ z) (G a (Ψ z))
          (mfderiv 𝓘(ℝ, E) I Ψ z (EuclideanSpace.single i 1))) →
      ∃ hw : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Φ z) a) Φ.source,
        (∀ a z, (hw a).weakGrad z =
          Q.toContinuousLinearEquiv.toContinuousLinearMap.adjoint ((hv a).weakGrad (Q z))) ∧
        (∀ z ∈ Φ.source, ∀ w a, (DeGiorgi.weakDifferential hw z w) a =
          g.inner (Φ z) (G a (Φ z)) (mfderiv 𝓘(ℝ, E) I Φ z w)) ∧
        (∀ P a r, DeGiorgi.weakSymmetryEnergy hw P a r =
          DeGiorgi.weakSymmetryEnergy hv (P.map Q.toLinearEquiv.toLinearMap) (Q a) r) ∧
        (∀ k ε a r, DeGiorgi.IsQuantitativelySymmetric hw k ε a r ↔
          DeGiorgi.IsQuantitativelySymmetric hv k ε (Q a) r) := by
  let Φ := Q.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph.trans Ψ
  have hsource : Φ.source = Q ⁻¹' Ψ.source := by
    change Set.univ ∩ Q ⁻¹' Ψ.source = Q ⁻¹' Ψ.source
    exact Set.univ_inter _
  have htarget : Φ.target = Ψ.target := by
    change Ψ.target ∩ Ψ.symm ⁻¹' Set.univ = Ψ.target
    simp only [Set.preimage_univ, Set.inter_univ]
  refine ⟨Φ, fun _ => rfl, fun _ => rfl, hsource, htarget, ?_⟩
  intro n g u G hv hgrad
  let hQ : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ (Q z)) a) (Q ⁻¹' Ψ.source) :=
    fun a => (hv a).compLinearIsometryEquiv (by norm_num) Q
  let hw : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Φ z) a) Φ.source :=
    fun a => DeGiorgi.MemW1pWitness.restrict Φ.open_source
      (fun z hz => (show z ∈ Set.univ ∩ Q ⁻¹' Ψ.source from hz).2) (hQ a)
  refine ⟨hw, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro z hz w a
    have hQz : z ∈ Q ⁻¹' Ψ.source := hsource ▸ hz
    have hD : mfderiv 𝓘(ℝ, E) I Φ z w =
        mfderiv 𝓘(ℝ, E) I Ψ (Q z) (Q w) := by
      change mfderiv 𝓘(ℝ, E) I (Ψ ∘ Q) z w = _
      have hlin : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Q z :=
        (Q.toContinuousLinearEquiv.contDiff : ContDiff ℝ ∞ _).contMDiff.mdifferentiableAt
          (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
      erw [mfderiv_comp_apply z (Ψ.mdifferentiableAt (by norm_num) hQz) hlin,
        mfderiv_eq_fderiv]
      erw [Q.toContinuousLinearEquiv.toContinuousLinearMap.fderiv]
      rfl
    change (DeGiorgi.weakDifferential hQ z w) a = _
    rw [DeGiorgi.weakDifferential_compLinearIsometryEquiv]
    rw [weakDifferential_eq_parametric_pairing Ψ hv hgrad, hD]
    rfl
  · intro P a r
    exact DeGiorgi.weakSymmetryEnergy_compLinearIsometryEquiv hv Q P a r
  · intro k ε a r
    have hsame : DeGiorgi.IsQuantitativelySymmetric hw k ε a r ↔
        DeGiorgi.IsQuantitativelySymmetric hQ k ε a r := by
      constructor
      · rintro ⟨hr, hb, P, hP, hs⟩
        exact ⟨hr, by simpa only [hsource] using hb, P, hP, hs⟩
      · rintro ⟨hr, hb, P, hP, hs⟩
        exact ⟨hr, by simpa only [hsource] using hb, P, hP, hs⟩
    exact hsame.trans
      (DeGiorgi.isQuantitativelySymmetric_compLinearIsometryEquiv_iff hv Q k ε a r)

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

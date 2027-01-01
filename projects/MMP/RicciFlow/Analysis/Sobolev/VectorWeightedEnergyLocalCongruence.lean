/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1CovariantGraph
import RicciFlow.Analysis.Sobolev.VectorWeightedCutoffLocality
import RicciFlow.Analysis.Sobolev.VectorWeightedGradientExtension
import RicciFlow.Analysis.Sobolev.VectorSupportedH1Localization

/-! # Exact agreement of local native weighted energies -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Compatible cutoff-weighted native values give identical local covariant energies. -/
def nativeVectorLocalEnergyCompatibilityContract
    (g : SmoothRiemannianMetric I M) (φ χ ψ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (Aφ Aχ Bχ Aψ Bψ : ℝ) (hAφ : 0 ≤ Aφ) (hAχ : 0 ≤ Aχ) (hBχ : 0 ≤ Bχ)
    (hAψ : 0 ≤ Aψ) (hBψ : 0 ≤ Bψ)
    (haφ : ∀ x, |φ x| ≤ Aφ) (haχ : ∀ x, |χ x| ≤ Aχ)
    (hbχ : ∀ x, Real.sqrt (g.inner x (gradFun g χ x) (gradFun g χ x)) ≤ Bχ)
    (haψ : ∀ x, |ψ x| ≤ Aψ)
    (hbψ : ∀ x, Real.sqrt (g.inner x (gradFun g ψ x) (gradFun g ψ x)) ≤ Bψ) : Prop :=
  ∀ U V : TopologicalSpace.Opens M,
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let qU := g.restrictOpen U
    let qV := g.restrictOpen V
    let EU := vectorOpenH1Isometry g U
    let EV := vectorOpenH1Isometry g V
    let j := TensorH1ComplToTensorL2 g 1 0
    let Cχ := vectorL2Mul g χ hχ Aχ hAχ haχ
    let Cψ := vectorL2Mul g ψ hψ Aψ hAψ haψ
    let QU := fun a : TensorH1Compl qU 1 0 =>
      ⟪tensor11L2Mul qU (fun x : U => φ x) (hφ.comp contMDiff_subtype_val)
          Aφ hAφ (fun x => haφ x) (tensorCovGradL2Compl qU 1 0 a),
        tensorCovGradL2Compl qU 1 0 a⟫_ℝ
    let QV := fun b : TensorH1Compl qV 1 0 =>
      ⟪tensor11L2Mul qV (fun x : V => φ x) (hφ.comp contMDiff_subtype_val)
          Aφ hAφ (fun x => haφ x) (tensorCovGradL2Compl qV 1 0 b),
        tensorCovGradL2Compl qV 1 0 b⟫_ℝ
    (∀ (a : TensorH1Compl qU 1 0) (b : TensorH1Compl qV 1 0),
      Cψ (j (EU a)) = Cχ (j (EV b)) → QU a = QV b) ∧
    ∀ (hsχ : tsupport χ ⊆ (U : Set M)) (hsψ : tsupport ψ ⊆ (V : Set M)),
      let Lχ := (exists_unique_vectorH1_cutoff_localization g U χ hχ
        Aχ Bχ hAχ hBχ haχ hbχ hsχ).choose
      let Lψ := (exists_unique_vectorH1_cutoff_localization g V ψ hψ
        Aψ Bψ hAψ hBψ haψ hbψ hsψ).choose
      ∀ a : TensorH1Compl g 1 0, QU (Lχ a) = QV (Lψ a)

/-- The actual native local covariant energy is independent of compatible cutoff descriptions. -/
theorem vector_local_energy_compatibility
    (g : SmoothRiemannianMetric I M) (φ χ ψ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (Aφ Aχ Bχ Aψ Bψ : ℝ) (hAφ : 0 ≤ Aφ) (hAχ : 0 ≤ Aχ) (hBχ : 0 ≤ Bχ)
    (hAψ : 0 ≤ Aψ) (hBψ : 0 ≤ Bψ)
    (haφ : ∀ x, |φ x| ≤ Aφ) (haχ : ∀ x, |χ x| ≤ Aχ)
    (hbχ : ∀ x, Real.sqrt (g.inner x (gradFun g χ x) (gradFun g χ x)) ≤ Bχ)
    (haψ : ∀ x, |ψ x| ≤ Aψ)
    (hbψ : ∀ x, Real.sqrt (g.inner x (gradFun g ψ x) (gradFun g ψ x)) ≤ Bψ)
    (hnearχ : ∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, χ y = 1)
    (hnearψ : ∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, ψ y = 1) :
    nativeVectorLocalEnergyCompatibilityContract
      g φ χ ψ hφ hχ hψ Aφ Aχ Bχ Aψ Bψ hAφ hAχ hBχ hAψ hBψ haφ haχ hbχ haψ hbψ := by
  unfold nativeVectorLocalEnergyCompatibilityContract
  intro U V _σU _σV qU qV EU EV j Cχ Cψ QU QV
  let G := tensorCovGradL2Compl g 1 0
  let Q := fun a : TensorH1Compl g 1 0 =>
    ⟪tensor11L2Mul g φ hφ Aφ hAφ haφ (G a), G a⟫_ℝ
  let Wχ := vectorH1Mul g χ hχ Aχ Bχ hAχ hBχ haχ hbχ
  let Wψ := vectorH1Mul g ψ hψ Aψ Bψ hAψ hBψ haψ hbψ
  have hχE (a : TensorH1Compl g 1 0) : Q (Wχ a) = Q a :=
    (vectorH1Mul_weighted_locality g φ φ χ hφ hφ hχ Aφ Aφ Aχ Bχ
      hAφ hAφ hAχ hBχ haφ haφ haχ hbχ hnearχ (fun _ => le_rfl) a).1
  have hψE (a : TensorH1Compl g 1 0) : Q (Wψ a) = Q a :=
    (vectorH1Mul_weighted_locality g φ φ ψ hφ hφ hψ Aφ Aφ Aψ Bψ
      hAφ hAφ hAψ hBψ haφ haφ haψ hbψ hnearψ (fun _ => le_rfl) a).1
  have hEU (a : TensorH1Compl qU 1 0) : Q (EU a) = QU a :=
    vector_open_H1_weighted_gradient g U φ hφ Aφ hAφ haφ a
  have hEV (b : TensorH1Compl qV 1 0) : Q (EV b) = QV b :=
    vector_open_H1_weighted_gradient g V φ hφ Aφ hAφ haφ b
  constructor
  · intro a b hab
    have he : Wψ (EU a) = Wχ (EV b) := by
      apply vectorH1ToTensorL2_injective g
      exact (DFunLike.congr_fun
        (vectorH1Mul_toL2 g ψ hψ Aψ Bψ hAψ hBψ haψ hbψ) (EU a)).trans
        (hab.trans (DFunLike.congr_fun
          (vectorH1Mul_toL2 g χ hχ Aχ Bχ hAχ hBχ haχ hbχ) (EV b)).symm)
    exact (hEU a).symm.trans ((hψE (EU a)).symm.trans
      ((congrArg Q he).trans ((hχE (EV b)).trans (hEV b))))
  · intro hsχ hsψ Lχ Lψ a
    have hχL : EU (Lχ a) = Wχ a :=
      (exists_unique_vectorH1_cutoff_localization g U χ hχ
        Aχ Bχ hAχ hBχ haχ hbχ hsχ).choose_spec.1.1 a
    have hψL : EV (Lψ a) = Wψ a :=
      (exists_unique_vectorH1_cutoff_localization g V ψ hψ
        Aψ Bψ hAψ hBψ haψ hbψ hsψ).choose_spec.1.1 a
    exact (hEU (Lχ a)).symm.trans ((congrArg Q hχL).trans ((hχE a).trans
      ((hψE a).symm.trans ((congrArg Q hψL).symm.trans (hEV (Lψ a))))))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end

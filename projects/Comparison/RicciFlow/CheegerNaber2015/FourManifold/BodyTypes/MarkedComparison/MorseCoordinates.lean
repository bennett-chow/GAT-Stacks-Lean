import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedComparison.SublevelTransport
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedComparison.CrossObservables

/-! Harmonic Euclidean parameters and the finite-product model for smooth sublevel boundaries. -/
noncomputable section
open Set Metric Filter Function Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Topology.Morse
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Keep the original harmonic chart topology and replace the coordinate Hilbert norm by
the equivalent finite-product norm used for the canonical Morse sublevel boundary atlas. -/
abbrev bodyMorseCoordinates (n : ℕ) : ModelWithCorners ℝ (MorseModel n) (Euc n) :=
  (𝓡 n).transContinuousLinearEquiv (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))

instance (n : ℕ) : (bodyMorseCoordinates n).Boundaryless where
  range_eq_univ := by
    rw [bodyMorseCoordinates,ModelWithCorners.transContinuousLinearEquiv_range,
      (𝓡 n).range_eq_univ,image_univ]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).surjective.range_eq

/-- A diffeomorphism of actual harmonic body neighborhoods is also smooth in these
equivalent finite-product models, with exactly the same underlying map. -/
def bodyMorseDiffeomorph {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [TopologicalSpace N] [ChartedSpace (Euc n) N] (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) :
    M ≃ₘ⟮bodyMorseCoordinates n, bodyMorseCoordinates n⟯ N :=
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let A := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) (𝓡 n) M L
  let B := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) (𝓡 n) N L
  (A.symm.trans e).trans B

/-- A source coordinate direction whose two slope tests are positive pushes forward to one
common intrinsic tangent direction, including for maps to an open subset of the body. -/
theorem exists_positive_mfderiv_of_chart_direction {n : ℕ} {H X : Type*}
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel n) H} {φ : Euc n → X} {f g : X → ℝ} {z : Euc n}
    (hφ : ContMDiffAt (𝓡 n) I ∞ φ z) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f (φ z))
    (hg : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ g (φ z)) {v : Euc n}
    (h₀ : 0 < fderiv ℝ (f ∘ φ) z v) (h₁ : 0 < fderiv ℝ (g ∘ φ) z v) :
    ∃ w : TangentSpace I (φ z), (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) f (φ z) w ∧
      (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) g (φ z) w := by
  have go {h : X → ℝ} (hh : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ h (φ z)) :
      fderiv ℝ (h ∘ φ) z v =
        mfderiv I 𝓘(ℝ, ℝ) h (φ z) (mfderiv (𝓡 n) I φ z v) := by
    have hd := mfderiv_comp z (hh.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    exact DFunLike.congr_fun hd v
  exact ⟨_,go hf ▸ h₀,go hg ▸ h₁⟩

/-- An open-subset restriction of a harmonic parameterization on a neighborhood of z. -/
theorem exists_parameter_lift_into_open {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (W : Opens M) {φ : Euc n → M} {z : Euc n} (hz : φ z ∈ W)
    (hφ : ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ z) :
    ∃ q : Euc n → W, (q z).val = φ z ∧ ContMDiffAt (𝓡 n) (bodyMorseCoordinates n) ∞ q z ∧
      (fun w => (q w).val) =ᶠ[𝓝 z] φ := by
  classical
  let q (w : Euc n) : W := if h : φ w ∈ W then ⟨φ w,h⟩ else ⟨φ z,hz⟩
  have he : (fun w => (q w).val) =ᶠ[𝓝 z] φ := by
    filter_upwards [hφ.continuousAt.eventually (W.isOpen.mem_nhds hz)] with y hy
    dsimp only [q]
    split_ifs with hmem
    · rfl
    · exact (hmem hy).elim
  refine ⟨q,he.self_of_nhds,?_,he⟩
  have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ q z := codRestr_contMDiffAt
    (V := W) (fun w => (q w).property) (hφ.congr_of_eventuallyEq he)
  simpa only [bodyMorseCoordinates,
    ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_right] using hc

end DifferentialGeometry.FourManifold

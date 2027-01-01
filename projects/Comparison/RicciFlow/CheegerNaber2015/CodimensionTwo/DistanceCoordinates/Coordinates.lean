import RicciFlow.CheegerNaber2015.CodimensionTwo.DistanceCoordinates.Landmarks
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.OriginalBall
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic

/-! A chart given by the genuine squared distances to nearby landmarks. -/
noncomputable section
open Manifold Set Metric Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M] [NeZero (Module.finrank ℝ (Euc n))]

/-- Arbitrarily nearby landmarks yield a system of half squared distance functions whose
joint differential is invertible and which is smooth on a common open neighborhood. -/
theorem exists_distance_landmarks_invertible (g : SmoothRiemannianMetric (𝓡 n) M) (p : M)
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ a : Fin n → M, (∀ i, a i ∈ U) ∧ ∃ W : Set M, IsOpen W ∧ p ∈ W ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ (euclideanTuple fun i => halfSquaredEDistOf g (a i)) W ∧
      (mfderiv (𝓡 n) (𝓡 n) (euclideanTuple fun i => halfSquaredEDistOf g (a i)) p).IsInvertible :=
      by
  obtain ⟨W, hW, hp, hsm⟩ := exists_open_smooth_halfSquaredEDistOf g p
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  choose a ha t ht _ hd using fun i => exists_landmark_mfderiv_of_tangent g p (b i)
    (b.ne_zero i) (inter_mem hU (hW.mem_nhds hp))
  let f := euclideanTuple (fun i => halfSquaredEDistOf g (a i))
  have hf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f W :=
    HorizontalLift.contMDiffOn_euclideanTuple fun i => hsm _ (ha i).2
  have hdf := (hf.contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp)
  let D := mfderiv (𝓡 n) (𝓡 n) f p
  have hinj : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have horth (i : Fin n) : g.inner p (b i) w = 0 := by
      let P := (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ)
      have he := DFunLike.congr_fun (P.hasMFDerivAt.comp p hdf.hasMFDerivAt).mfderiv w
      change mfderiv (𝓡 n) 𝓘(ℝ) (halfSquaredEDistOf g (a i)) p w = P (D w) at he
      change D w = 0 at hw
      rw [hd i w, hw] at he
      change -(t i * g.inner p (b i) w) = 0 at he
      rw [neg_eq_zero, mul_eq_zero] at he
      exact he.resolve_left (ht i).ne'
    have hzero : (g.inner p w).toLinearMap = 0 := by
      apply b.ext
      intro i
      exact (g.symm p w (b i)).trans (horth i)
    by_contra hne
    exact (g.pos p w hne).ne' (DFunLike.congr_fun hzero w)
  refine ⟨a, fun i => (ha i).1, W, hW, hp, hf, ?_⟩
  exact ⟨(D.toLinearMap.linearEquivOfInjective hinj rfl).toContinuousLinearEquiv, rfl⟩

/-- Smooth inverse coordinates built from squared distance to n arbitrarily nearby points. -/
theorem exists_distance_landmark_chart (g : SmoothRiemannianMetric (𝓡 n) M) (p : M)
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ a : Fin n → M, (∀ i, a i ∈ U) ∧
      ∃ P : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Euc n) ∞, p ∈ P.source ∧
        EqOn (euclideanTuple fun i => halfSquaredEDistOf g (a i)) P P.source := by
  obtain ⟨a, ha, W, hW, hp, hF, hD⟩ := exists_distance_landmarks_invertible g p hU
  let f := euclideanTuple fun i => halfSquaredEDistOf g (a i)
  have h1 : ContMDiffAt (𝓡 n) (𝓡 n) 1 f p :=
    (hF.contMDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast le_top)
  obtain ⟨P, hpP, he⟩ := Coordinates.contMDiffAt_isLocalDiffeomorphAt_of_mfderiv
    (n := 1) le_rfl (by exact_mod_cast (WithTop.one_ne_top : (1 : ℕ∞) ≠ ⊤)) h1 hD
  let V := W ∩ P.source
  have hV : IsOpen V := hW.inter P.open_source
  have hfV := hF.mono (inter_subset_left (s := W) (t := P.source))
  obtain ⟨Q, hpQ, _, hQ⟩ := Coordinates.exists_partialDiffeomorph_of_contMDiffOn_infty hV
    (show p ∈ V from ⟨hp, hpP⟩) hfV (by
      intro z hz
      have hloc : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) 1 f z := ⟨P, hz.2, he⟩
      have hmd := (hfV.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp)
      exact hmd.isInvertible_mfderiv_iff.mp (hloc.isInvertible_mfderiv (by norm_num)))
  exact ⟨a, ha, Q, hpQ, hQ⟩

end DifferentialGeometry.Geometry.Riemannian

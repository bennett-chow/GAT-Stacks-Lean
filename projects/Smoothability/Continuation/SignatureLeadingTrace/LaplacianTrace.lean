import Continuation.SignatureLeadingTrace.HessianTrace

/-! # Signature traces of the leading radial coefficient -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory
open CurvatureCoordinates4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The scalar normal-Jacobian terms cancel in the actual inserted connection
Laplacian trace of the leading coefficient. -/
theorem radialHeatLeadingSection_hodgeStar_laplacian_trace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ (y : M), y ∈ U →
        ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o y
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (radialHeatLeadingSection g p
              (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) y)
          ![radialTransportSection g p (b (pairLeft i)) y,
            radialTransportSection g p (b (pairRight i)) y] =
        (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹ *
          ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o y
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (radialTransportAlternatingSection g p
                (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) y)
            ![radialTransportSection g p (b (pairLeft i)) y,
              radialTransportSection g p (b (pairRight i)) y] := by
  obtain ⟨U, ho, hp, hD, hH⟩ := radialHeatLeadingSection_hodgeStar_hessian_trace g o p b hON hpos
  obtain ⟨V, hV, hpV, _, hlead⟩ := radialHeatLeadingSection_contMDiffOn g p
  obtain ⟨W, hW, hpW, _, hforms⟩ := radialTransportAlternatingSection_contMDiffOn g p
  refine ⟨U ∩ (V ∩ W), ho.inter (hV.inter hW), ⟨hp, hpV, hpW⟩,
    fun y hy => hD hy.1, ?_⟩
  intro y hy
  let D := (LeviCivita g).alternating 2
  let S := metricHodgeStarTwoFormEndomorphism g o
  let e := fun k : Fin (Module.finrank ℝ E) => smoothOrthoFrame g y k y
  let v (i : Fin 6) := ![radialTransportSection g p (b (pairLeft i)) y,
    radialTransportSection g p (b (pairRight i)) y]
  have ht (σ : Fin 6 → ∀ z : M, TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ)
      (hσ : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
        (fun z => (⟨z, σ i z⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y) :
      (∑ i : Fin 6, S y (rawBundleConnLap g D (σ i) y) (v i)) =
        ∑ k : Fin (Module.finrank ℝ E), ∑ i : Fin 6,
          S y (D.hessian (LeviCivita g) (σ i) y (e k) (e k)) (v i) := by
    calc
      _ = ∑ i : Fin 6, ∑ k : Fin (Module.finrank ℝ E),
          S y (D.hessian (LeviCivita g) (σ i) y (e k) (e k)) (v i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [rawBundleConnLap_eq_sum_hessian_of_contMDiffAt g D inferInstance (hσ i)]
        simp only [_root_.map_sum, ContinuousAlternatingMap.sum_apply, e]
      _ = _ := Finset.sum_comm
  let α (i : Fin 6) := radialTransportAlternatingSection g p
    (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])
  let A (i : Fin 6) := radialHeatLeadingSection g p
    (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])
  have hα (i) : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun z => (⟨z, α i z⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y :=
    ((hforms 2 _).contMDiffAt (hW.mem_nhds hy.2.2)).of_le (by simp)
  have hA (i) : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun z => (⟨z, A i z⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y :=
    ((hlead 2 _).contMDiffAt (hV.mem_nhds hy.2.1)).of_le (by simp)
  change (∑ i : Fin 6, S y (rawBundleConnLap g D (A i) y) (v i)) =
    (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹ *
      ∑ i : Fin 6, S y (rawBundleConnLap g D (α i) y) (v i)
  rw [ht A hA, ht α hα, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => hH y hy.1 (e k) (e k))

end IndexTheory

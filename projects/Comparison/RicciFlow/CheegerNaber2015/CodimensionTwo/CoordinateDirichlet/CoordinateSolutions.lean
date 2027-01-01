import RicciFlow.CheegerNaber2015.CodimensionTwo.CoordinateDirichlet.Ellipticity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Poincare
import DifferentialGeometry.Analysis.Elliptic.Euclidean.Dirichlet.AffineBoundary

/-! Actual smooth harmonic replacements of the coordinate functions on a common disk. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology ContDiff ENNReal
namespace DeGiorgi
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Sobolev.Euclidean
  DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
variable {d : ℕ} [NeZero d]
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The same disk constant works for all smooth positive conductivities and all coordinate
directions. The Dirichlet representative takes the specified pointwise boundary values. -/
theorem exists_harmonic_coordinates_with_affine_energy_bound (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ B : SmoothEllipticBilinearForm d (univ : Set (Euc d)),
      (∀ x, (B.a x).PosDef) → ∀ l > (0 : ℝ),
      (∀ x ∈ ball (0 : Euc d) R, ∀ ξ, l * ‖ξ‖ ^ 2 ≤ ⟪ξ, matMulE (B.a x) ξ⟫) →
      ∀ j : Fin d, ∃ v : Euc d → ℝ,
      ContDiffOn ℝ ∞ v (ball 0 R) ∧ ContinuousOn v (closedBall 0 R) ∧
      (∀ x ∈ sphere 0 R, v x = x j) ∧
      (∀ x ∈ ball 0 R, (∑ i : Fin d,
        fderiv ℝ (fun z => matMulE (B.a z) (smoothGradField v z) i) x
          (EuclideanSpace.single i 1)) = 0) ∧
      (∫ x in ball (0 : Euc d) R, ‖smoothGradField v x - EuclideanSpace.single j 1‖ ^ (2 : ℝ))
          ^ (1 / (2 : ℝ)) ≤ l⁻¹ * (∫ x in ball (0 : Euc d) R,
        ‖matMulE (B.a x) (EuclideanSpace.single j 1) - EuclideanSpace.single j 1‖
          ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ∧
      (eLpNorm (fun x => v x - x j) 2 (volume.restrict (ball 0 R))).toReal ≤
        C * (l⁻¹ * (∫ x in ball (0 : Euc d) R,
          ‖matMulE (B.a x) (EuclideanSpace.single j 1) - EuclideanSpace.single j 1‖
            ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) := by
  let Ω := ball (0 : Euc d) R
  let μ := volume.restrict Ω
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C,hC,hP⟩ := exists_poincare_constant (Ω := Ω) hd isOpen_ball isBounded_ball
  refine ⟨C,hC,fun B hpos l hl hco j => ?_⟩
  let e := EuclideanSpace.single j (1 : ℝ)
  obtain ⟨A,u,_,hAB,_,hu,ht,_,_,_,_⟩ :=
    exists_smooth_dirichlet_solution_of_posDef hd B hpos 0 R e 0
  have htr : MemH01 (fun x => u x - x j) Ω := by
    simpa [e, EuclideanSpace.inner_single_left] using ht
  have hab : EqOn A.a B.a Ω := fun x _ => congrFun hAB x
  have hsol := isHomogeneousWeakSolution_isSolution hu
  obtain ⟨v,hv,hvc,huv,hbd⟩ := hsol.exists_continuous_closedBall_representative_of_coordinate_trace
    hd hR B hab j htr
  obtain ⟨J,hJ⟩ := exists_memW1pWitness_of_contDiffOn_closedBall (u := fun x : Euc d => x j)
    isOpen_univ (contDiff_piLp_apply 2).contDiffOn (subset_univ (closedBall (0 : Euc d) R)) 2
  have hJ' : J.weakGrad =ᵐ[μ] fun _ => e := Eventually.of_forall fun x => by
    ext l
    rw [hJ, ← EuclideanSpace.coe_proj ℝ, (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).fderiv]
    simp [e, eq_comm]
  let H := htr.memW1p.someWitness
  let A' := A.withCoercivity l hl (by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    rw [hAB]; exact hco x hx)
  have hwsol : IsHomogeneousWeakSolution A (fun x => (u x - x j) + x j) := by simpa using hu
  have hh := affine_dirichlet_energy_le_flux_error isOpen_ball A' htr H J e hJ'
    ⟨hwsol.1, fun h y hy hY => hwsol.2 h y hy hY⟩
  change _ ≤ l⁻¹ * (∫ x in Ω, ‖matMulE (A.a x) e - e‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) at hh
  rw [hAB] at hh
  have he : (fun x : Euc d => v x - x j) =ᵐ[μ] fun x => u x - x j :=
    huv.symm.sub EventuallyEq.rfl
  let W : MemW1pWitness 2 (fun x : Euc d => v x - x j) Ω :=
    { memLp := H.memLp.ae_eq he.symm
      weakGrad := H.weakGrad
      weakGrad_component_memLp := H.weakGrad_component_memLp
      isWeakGrad := fun b => (H.isWeakGrad b).congr_ae he.symm EventuallyEq.rfl }
  have hclass := W.weakGrad_ae_eq_smoothGradField (by norm_num) isOpen_ball
    ((hv.sub (contDiff_piLp_apply 2).contDiffOn).of_le (by norm_cast))
  have hDj : (∫ x in Ω, ‖H.weakGrad x‖ ^ (2 : ℝ)) =
      ∫ x in Ω, ‖smoothGradField v x - e‖ ^ (2 : ℝ) := by
    apply integral_congr_ae
    filter_upwards [hclass, ae_restrict_mem isOpen_ball.measurableSet] with x hx hxΩ
    congr 2
    rw [show H.weakGrad x = _ from hx]
    ext b
    change fderiv ℝ (fun z => v z - (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ) z) x _ =
      fderiv ℝ v x _ - e b
    rw [fderiv_fun_sub ((hv.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hxΩ))
      (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).differentiableAt]
    simp only [EuclideanSpace.coe_proj, sub_apply, sub_right_inj]
    rw [← EuclideanSpace.coe_proj ℝ, (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).fderiv]
    simp [e, eq_comm]
  refine ⟨v,hv,hvc,hbd,hsol.divergence_smooth_representative_eq_zero isOpen_ball B hab
    (hv.of_le (by norm_cast)) huv, hDj ▸ hh, ?_⟩
  rw [← norm_gradLpOfWitness_eq] at hh
  change (eLpNorm (fun x : Euc d => v x - x j) 2 μ).toReal ≤ _
  rw [eLpNorm_congr_ae he, ← Lp.norm_toLp _ H.memLp]
  exact (hP htr H).trans (mul_le_mul_of_nonneg_left hh hC)

end DeGiorgi

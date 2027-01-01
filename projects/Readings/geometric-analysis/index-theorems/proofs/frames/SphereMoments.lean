import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First and second coordinate moments of the unit sphere with Euclidean area. -/

noncomputable section
open MeasureTheory Metric Set
open scoped Pointwise Real
namespace IndexTheory.AngularLimit

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
local notation "σ" => Measure.toSphere (volume : Measure V)

private def act (e : V ≃ₗᵢ[ℝ] V) (y : S) : S :=
  ⟨e y, by simp⟩

private theorem integral_act (e : V ≃ₗᵢ[ℝ] V) (f : S → ℝ) :
    (∫ y, f (act e y) ∂σ) = ∫ y, f y ∂σ := by
  have he : Continuous (act e) := by unfold act; fun_prop
  have hm : Measure.map (act e) σ = σ := by
    ext s hs
    rw [Measure.map_apply he.measurable hs, Measure.toSphere_apply' _ (he.measurable hs),
      Measure.toSphere_apply' _ hs]
    congr 1
    have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' ((act e) ⁻¹' s)) =
        e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext x
      constructor
      · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨t, ht, _, ⟨act e y, hy, rfl⟩, (map_smul e t y.val).symm⟩
      · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, h⟩
        refine ⟨t, ht, _, ⟨act e.symm y, ?_, rfl⟩, ?_⟩
        · show act e (act e.symm y) ∈ s
          simpa [act] using hy
        · apply e.injective
          rw [map_smul]
          simpa [act] using h
    rw [hset, e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]
  have emb : MeasurableEmbedding (act e) := by
    apply (he.isClosedEmbedding ?_).measurableEmbedding
    intro x y h
    exact Subtype.ext (e.injective (congrArg Subtype.val h))
  exact MeasurePreserving.integral_comp ⟨he.measurable, hm⟩ emb f

theorem area_three : Measure.real σ univ = 2 * π ^ 2 := by
  rw [Measure.toSphere_real_apply_univ, Measure.real, EuclideanSpace.volume_ball]
  have hg : Real.Gamma (4 / 2 + 1) = 2 := by
    convert! Real.Gamma_nat_eq_factorial 2 using 1
    norm_num [Nat.factorial]
  have hp : √π ^ 4 = π ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  norm_num [finrank_euclideanSpace, hg, hp, ENNReal.toReal_ofReal (by positivity : 0 ≤ π^2 / 2)]
  ring

theorem first_moment (i : Fin 4) : (∫ y : S, y.val i ∂σ) = 0 := by
  have h := integral_act (LinearIsometryEquiv.neg ℝ) (fun y => y.val i)
  change (∫ y : S, -(y.val i) ∂σ) = _ at h
  rw [integral_neg] at h
  linarith

theorem second_moment (i : Fin 4) :
    (∫ y : S, (y.val i) ^ 2 ∂σ) = π ^ 2 / 2 := by
  have he (j : Fin 4) : (∫ y : S, (y.val j)^2 ∂σ) = ∫ y : S, (y.val i)^2 ∂σ := by
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    simpa [act, e] using integral_act e (fun y => y.val i ^ 2)
  have hsum (y : S) : ∑ j, (y.val j)^2 = 1 := by
    have hy : ‖y.val‖ = 1 := by simp
    simpa [Real.norm_eq_abs, sq_abs, hy] using (EuclideanSpace.norm_sq_eq y.val).symm
  have hi (j : Fin 4) : Integrable (fun y : S => (y.val j)^2) σ :=
    (show Continuous (fun y : S => (y.val j)^2) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_finsetSum (μ := σ) Finset.univ
    (f := fun j (y : S) => (y.val j)^2) (fun j _ => hi j)
  simp_rw [hsum, he] at h
  rw [integral_const, area_three] at h
  simp at h
  linarith

end IndexTheory.AngularLimit

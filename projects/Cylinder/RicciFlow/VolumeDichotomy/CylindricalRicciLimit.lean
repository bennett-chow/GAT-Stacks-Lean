import RicciFlow.VolumeDichotomy.FourDimensionalRicciReaction
import RicciFlow.VolumeDichotomy.CylindricalReactionZero

/-! # Ricci reaction limits from actual scalar-normalized sectional frames -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace RicciFlow.VolumeDichotomy

/-- The scalar-one horizontal Ricci square is the reaction polynomial. -/
theorem horizontal_ricci_square_eq_reaction
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hs : B.IsHermitian) (ht : B.trace = 1 / 2) :
    2 * (∑ i : Fin 3, ∑ j : Fin 3,
      ((1 / 2 : ℝ) * (if i = j then 1 else 0) - B i j)^2) - 1 =
      -2 * (B.trace ^ 2 - (B * B).trace) := by
  have hsym (i j : Fin 3) : B j i = B i j := hs.apply i j
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three] at ht
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three]
  norm_num
  rw [hsym 0 1,hsym 0 2,hsym 1 2]
  nlinarith [sq_nonneg (B 0 0 + B 1 1 + B 2 2 - 1 / 2)]

/-- A normalized cylindrical matrix has zero reaction in every rotated frame. -/
theorem normalizedCylinderSectionalMatrices_reaction_zero
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ normalizedCylinderSectionalMatrices) :
    B.trace ^ 2 - (B * B).trace = 0 := by
  have ht := normalizedCylinderSectionalMatrices_trace hB
  obtain ⟨u, hu, rfl⟩ := hB
  have hu₁ : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hs := EuclideanSpace.real_norm_sq_eq u
  rw [hu₁,one_pow] at hs
  simp only [Fin.sum_univ_three] at hs
  simp only [normalizedCylinderSectionalMatrix,Matrix.trace,Matrix.diag,
    Matrix.mul_apply,Matrix.vecMulVec_apply,Fin.sum_univ_three] at ht ⊢
  nlinarith [sq_nonneg (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1)]

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- Radial decay transfers the actual ambient Ricci norm to the horizontal
matrix limit, with scalar normalization performed at each original center. -/
theorem scalar_frame_ricci_square_tendsto
    (v : ℕ → ScalarSectionalFrame g f) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : Tendsto (fun n => (v n).matrix) atTop (𝓝 B))
    (hn : ∀ i : Fin 4, Tendsto (fun n => ricciTensor
      (scaleMetric _ (v n).scalar_pos g) (v n).center
      ((v n).basis 0) ((v n).basis i)) atTop (𝓝 0))
    (hR : ∀ i j : Fin 3, Tendsto (fun n => metricRm04
      (scaleMetric _ (v n).scalar_pos g) (v n).center
      ![(v n).basis 0,(v n).basis i.succ,(v n).basis j.succ,(v n).basis 0])
      atTop (𝓝 0)) :
    Tendsto (fun n => normSq0S g (v n).center 2 (metricRicciAt g (v n).center) /
      metricScalarAt g (v n).center ^ 2) atTop
      (𝓝 (∑ i : Fin 3, ∑ j : Fin 3,
        ((1 / 2 : ℝ) * (if i = j then 1 else 0) - B i j)^2)) := by
  have hentry (i j : Fin 3) := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hB i) j)
  have hexact (n : ℕ) : normSq0S g (v n).center 2 (metricRicciAt g (v n).center) /
      metricScalarAt g (v n).center ^ 2 =
      normSq0S (scaleMetric _ (v n).scalar_pos g) (v n).center 2
        (metricRicciAt (scaleMetric _ (v n).scalar_pos g) (v n).center) := by
    rw [metricRicciAt_scaleMetric,normSq0S_scale]
    simp [div_eq_mul_inv,inv_pow,mul_comm]
  simp_rw [hexact,ricci_norm_sq_in_horizontal_sectional_frame _ _ _ (v _).orthonormal]
  have hs (n : ℕ) : metricScalarAt (scaleMetric _ (v n).scalar_pos g) (v n).center = 1 := by
    rw [metricScalarAt_scaleMetric]
    exact inv_mul_cancel₀ (ne_of_gt (v n).scalar_pos)
  simp only [hs]
  have hh := (hn 0).pow 2
  have hc := (tendsto_finsetSum (Finset.univ : Finset (Fin 3))
    (fun i _ => (hn i.succ).pow 2)).const_mul 2
  have hhor := tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ (fun j _ =>
      ((((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 2 : ℝ))
        atTop (𝓝 (1 / 2))).sub (hn 0)).mul_const (if i = j then 1 else 0)).sub
        (hentry i j) |>.add (hR i j)).pow 2))
  simpa only [zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero,
    zero_add,sub_zero,add_zero,ScalarSectionalFrame.matrix] using (hh.add hc).add hhor

/-- The ambient normalized reaction converges to the horizontal defect. -/
theorem scalar_frame_ricci_reaction_tendsto
    (v : ℕ → ScalarSectionalFrame g f) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : Tendsto (fun n => (v n).matrix) atTop (𝓝 B))
    (hn : ∀ i : Fin 4, Tendsto (fun n => ricciTensor
      (scaleMetric _ (v n).scalar_pos g) (v n).center
      ((v n).basis 0) ((v n).basis i)) atTop (𝓝 0))
    (hR : ∀ i j : Fin 3, Tendsto (fun n => metricRm04
      (scaleMetric _ (v n).scalar_pos g) (v n).center
      ![(v n).basis 0,(v n).basis i.succ,(v n).basis j.succ,(v n).basis 0])
      atTop (𝓝 0))
    (hsym : B.IsHermitian) (ht : B.trace = 1 / 2) :
    Tendsto (fun n => 2 * (normSq0S g (v n).center 2 (metricRicciAt g (v n).center) /
      metricScalarAt g (v n).center ^ 2) - 1) atTop
      (𝓝 (-2 * (B.trace ^ 2 - (B * B).trace))) := by
  have h := ((scalar_frame_ricci_square_tendsto v B hB hn hR).const_mul 2).sub_const 1
  rw [horizontal_ricci_square_eq_reaction B hsym ht] at h
  exact h

/-- Convergence to any rotated scalar-one cylinder gives the original Ricci
ratio, on the original sequence rather than a further subsequence. -/
theorem scalar_frame_ricci_ratio_tendsto_one
    (v : ℕ → ScalarSectionalFrame g f) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : Tendsto (fun n => (v n).matrix) atTop (𝓝 B))
    (hn : ∀ i : Fin 4, Tendsto (fun n => ricciTensor
      (scaleMetric _ (v n).scalar_pos g) (v n).center
      ((v n).basis 0) ((v n).basis i)) atTop (𝓝 0))
    (hR : ∀ i j : Fin 3, Tendsto (fun n => metricRm04
      (scaleMetric _ (v n).scalar_pos g) (v n).center
      ![(v n).basis 0,(v n).basis i.succ,(v n).basis j.succ,(v n).basis 0])
      atTop (𝓝 0))
    (hcyl : B ∈ normalizedCylinderSectionalMatrices) :
    Tendsto (fun n => 2 * normSq0S g (v n).center 2 (metricRicciAt g (v n).center) /
      metricScalarAt g (v n).center ^ 2) atTop (𝓝 1) := by
  have hsym : B.IsHermitian := by
    obtain ⟨u, hu, rfl⟩ := hcyl
    apply Matrix.IsHermitian.ext
    intro i j
    simp [normalizedCylinderSectionalMatrix,Matrix.vecMulVec_apply]
    ring
  have h := scalar_frame_ricci_reaction_tendsto v B hB hn hR hsym
    (normalizedCylinderSectionalMatrices_trace hcyl)
  rw [normalizedCylinderSectionalMatrices_reaction_zero hcyl] at h
  have h' := h.add_const 1
  convert h' using 1 <;> simp [mul_div_assoc]

end RicciFlow.VolumeDichotomy

import RicciFlow.VolumeDichotomy.CylindricalRicciLimit
import RicciFlow.VolumeDichotomy.ScalarScaleRadialDecay
import RicciFlow.VolumeDichotomy.HighPowerQuotients
import RicciFlow.VolumeDichotomy.UniformCylindricalReaction

/-! # Full ambient Ricci reaction on scalar-scale escaping sequences -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The direct soliton radial-decay argument determines the ambient reaction on
an entire admissible sequence from its actual horizontal matrix limit. -/
theorem ambient_ricci_reaction_tendsto_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → ProbabilityTheory.Kernel ℝ M) [∀ y, ProbabilityTheory.IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (v : ℕ → ScalarSectionalFrame g f) {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : Tendsto (fun n => (v n).matrix) atTop (𝓝 D))
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0)) :
    Tendsto (fun n => scalarRicciRatio g (v n).center - 1) atTop
      (𝓝 (-2 * (D.trace ^ 2 - (D * D).trace))) := by
  have hm : D ∈ horizontalSectionalLimits g f :=
    mem_sectionalClusterSet_iff.mpr ⟨v,hf,hq,hD⟩
  obtain ⟨ht,hpos⟩ := horizontalSectionalLimit_trace_and_posSemidef hn hdim hzero κ
    hcompare hreg hexclude hvol hm
  have hnrm := scalar_sectional_frame_radial_ricci_tendsto_zero_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude v hf hq
  have hRm (i j : Fin 3) := scalar_sectional_frame_radial_rm_tendsto_zero_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude v hf hq 0 i.succ j.succ
  simpa only [scalarRicciRatio,mul_div_assoc] using
    scalar_frame_ricci_reaction_tendsto v D hD hnrm hRm hpos.isHermitian ht

/-- Every admissible rank-one horizontal limit has full ambient Ricci ratio one. -/
theorem ambient_ricci_ratio_tendsto_one_of_rank_one
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → ProbabilityTheory.Kernel ℝ M) [∀ y, ProbabilityTheory.IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (v : ℕ → ScalarSectionalFrame g f) {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : Tendsto (fun n => (v n).matrix) atTop (𝓝 D))
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0))
    (hrank : D.rank = 1) :
    Tendsto (fun n => scalarRicciRatio g (v n).center) atTop (𝓝 1) := by
  have hm : D ∈ horizontalSectionalLimits g f :=
    mem_sectionalClusterSet_iff.mpr ⟨v,hf,hq,hD⟩
  obtain ⟨ht,hpos⟩ := horizontalSectionalLimit_trace_and_posSemidef hn hdim hzero κ
    hcompare hreg hexclude hvol hm
  have hz := (cylindricalReaction_eq_zero_iff_rank_one hpos ht).mpr hrank
  have h := ambient_ricci_reaction_tendsto_of_zero_avr hn hdim hzero κ hcompare hreg
    hexclude hvol v hD hf hq
  rw [hz] at h
  simpa using h.add_const 1

/-- The geometric ambient reaction differs from the horizontal polynomial by
an error tending uniformly to zero on the full scalar-scale end. -/
theorem ambient_ricci_reaction_residual_tendsto_zero
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → ProbabilityTheory.Kernel ℝ M) [∀ y, ProbabilityTheory.IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
 :
    Tendsto (fun v : ScalarSectionalFrame g f => scalarRicciRatio g v.center - 1 +
      2 * (v.matrix.trace ^ 2 - (v.matrix * v.matrix).trace))
      (scalarScaleEnd (fun v => f v.center) (fun v => metricScalarAt g v.center)) (𝓝 0) := by
  let : FirstCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))
  obtain ⟨C,hC⟩ := horizontal_sectional_uniform_bound_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude
  apply tendsto_iff_seq_tendsto.mpr
  intro v hv
  apply tendsto_of_subseq_tendsto
  intro ns hns
  let box : Set (Matrix (Fin 3) (Fin 3) ℝ) := (Icc (-C) C).matrix
  have hb : ∀ᶠ n in atTop, (v (ns n)).matrix ∈ box :=
    ((hv.comp hns).eventually hC).mono fun n hn i j => abs_le.mp (hn i j)
  obtain ⟨D,_,k,hk,hD⟩ := (isCompact_Icc.matrix : IsCompact box).tendsto_subseq' hb.frequently
  let w : ℕ → ScalarSectionalFrame g f := fun n => v (ns (k n))
  obtain ⟨hf,hq⟩ := tendsto_scalarScaleEnd_iff.mp (hv.comp (hns.comp hk.tendsto_atTop))
  have hr := ambient_ricci_reaction_tendsto_of_zero_avr hn hdim hzero κ hcompare hreg
    hexclude hvol w hD hf hq
  have hd : Tendsto (fun n => (w n).matrix.trace ^ 2 -
      ((w n).matrix * (w n).matrix).trace) atTop (𝓝 (D.trace ^ 2 - (D*D).trace)) :=
    (((continuous_id.matrix_trace.pow 2).sub
      ((continuous_id.matrix_mul continuous_id).matrix_trace)).tendsto D).comp hD
  refine ⟨k,?_⟩
  convert hr.add (hd.const_mul 2) using 1 <;> simp [w]

/-- A single open neighborhood of the entire cylindrical orbit controls the
actual Ricci ratio at every sufficiently far-out admissible center. -/
theorem uniform_ambient_ricci_ratio_near_cylinder
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → ProbabilityTheory.Kernel ℝ M) [∀ y, ProbabilityTheory.IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (Matrix (Fin 3) (Fin 3) ℝ), IsOpen U ∧
      normalizedCylinderSectionalMatrices ⊆ U ∧
      ∀ᶠ v in scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
        (fun v => metricScalarAt g v.center),
        v.matrix ∈ U → |scalarRicciRatio g v.center - 1| < ε := by
  let P := fun A : Matrix (Fin 3) (Fin 3) ℝ => 2 * (A.trace ^ 2 - (A*A).trace)
  have hP : Continuous P := continuous_const.mul
    ((continuous_id.matrix_trace.pow 2).sub ((continuous_id.matrix_mul continuous_id).matrix_trace))
  let U := {A | |P A| < ε / 2}
  refine ⟨U,isOpen_lt hP.abs continuous_const,?_,?_⟩
  · intro A hA
    change |2 * (A.trace ^ 2 - (A*A).trace)| < ε / 2
    rw [normalizedCylinderSectionalMatrices_reaction_zero hA]
    simpa using half_pos hε
  · have hr := (ambient_ricci_reaction_residual_tendsto_zero hn hdim hzero κ
      hcompare hreg hexclude hvol).abs.eventually
      (gt_mem_nhds (show |(0 : ℝ)| < ε / 2 by simpa only [abs_zero] using half_pos hε))
    filter_upwards [hr] with v hv hU
    have hU' : |P v.matrix| < ε / 2 := hU
    calc
      |scalarRicciRatio g v.center - 1| =
          |(scalarRicciRatio g v.center - 1 + P v.matrix) - P v.matrix| := by congr 1; ring
      _ ≤ |scalarRicciRatio g v.center - 1 + P v.matrix| + |P v.matrix| := abs_sub _ _
      _ < ε := by dsimp [P] at hU' ⊢; linarith

/-- Away from any prescribed open cylindrical neighborhood, the actual
ambient Ricci ratio stays strictly below one by a uniform amount. -/
theorem uniform_ambient_ricci_ratio_gap_outside_cylinder
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → ProbabilityTheory.Kernel ℝ M) [∀ y, ProbabilityTheory.IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    {U : Set (Matrix (Fin 3) (Fin 3) ℝ)} (hU : IsOpen U)
    (horbit : normalizedCylinderSectionalMatrices ⊆ U) :
    ∃ δ > (0 : ℝ), ∀ᶠ v in scalarScaleEnd
      (fun v : ScalarSectionalFrame g f => f v.center) (fun v => metricScalarAt g v.center),
      v.matrix ∈ U ∨ scalarRicciRatio g v.center < 1 - δ := by
  obtain ⟨δ,hδ,hgap⟩ := uniform_sectional_reaction_gap_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol hU horbit
  have hr := (ambient_ricci_reaction_residual_tendsto_zero hn hdim hzero κ
    hcompare hreg hexclude hvol).abs.eventually
      (gt_mem_nhds (show |(0 : ℝ)| < δ by simpa only [abs_zero] using hδ))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hgap,hr] with v hv he
  rcases hv with hv | hv
  · exact Or.inl hv
  · exact Or.inr (by have hu := (abs_lt.mp he).2; linarith)

end RicciFlow.VolumeDichotomy

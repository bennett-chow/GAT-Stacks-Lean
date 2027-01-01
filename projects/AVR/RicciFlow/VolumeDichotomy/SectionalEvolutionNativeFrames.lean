import RicciFlow.VolumeDichotomy.SectionalEvolutionFrameCharts
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.UniformParameter
import DifferentialGeometry.Geometry.Metric.Convergence.Restriction

/-! Native fixed-point frame extraction from intrinsic smooth metric convergence.
Finite bad prefixes of the prescribed normal are harmless. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Intrinsic all-order metric convergence supplies all actual chart Gram jets. -/
theorem chartGram_mapCInf_of_metricConvergence
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ R : SmoothRiemannianMetric I M)
    (hg : MetricCInfConvergenceOnCompacts g g₀ R) (y : M)
    (i j : CoordinateIdx (𝕜 := ℝ) E) :
    MapCInfConvergenceOnCompacts (extChartAt I y).target
      (fun n => chartGramOnE (g n) y i j) (chartGramOnE g₀ y i j) := by
  intro K hK hKt p epsilon hepsilon
  have hconv : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ (univ : Set Unit),
        metricDerivNormSupOn K p (g n) g₀ R < epsilon := by
    intro K hK p epsilon hepsilon
    obtain ⟨N, hN⟩ := hg K hK p epsilon hepsilon
    exact ⟨N, fun n hn _ _ => hN n hn⟩
  have hjet (r : Fin (p + 1)) : ∀ᶠ n in atTop, ∀ x ∈ K,
      mapDerivNorm r.val (chartGramOnE (g n) y i j) (chartGramOnE g₀ y i j) x ≤ epsilon := by
    obtain ⟨N, hN⟩ := chartGram_jets_uniform_of_metric_convergence
      (fun n (_ : Unit) => g n) (fun (_ : Unit) => g₀) R hconv y i j
      hK hKt r.val hepsilon
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    change ‖iteratedFDeriv ℝ r.val
      (chartGramOnE (g n) y i j - chartGramOnE g₀ y i j) x‖ ≤ epsilon
    rw [iteratedFDeriv_sub_apply (i := r.val)
      (((chartGramOnE_contDiffOn (g n) y i j).contDiffAt
        ((isOpen_extChartAt_target y).mem_nhds (hKt hx))).of_le (by simp))
      (((chartGramOnE_contDiffOn g₀ y i j).contDiffAt
        ((isOpen_extChartAt_target y).mem_nhds (hKt hx))).of_le (by simp))]
    exact hN n hn () (mem_univ ()) x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_all.mpr hjet)
  refine ⟨N, fun n hn r hr x hx => ?_⟩
  exact hN n hn ⟨r, Nat.lt_succ_iff.mpr hr⟩ x hx

/-- Native fixed-point extraction preserving the given minimizing frames.
No extended-chart inverse casts occur in this public interface. -/
theorem exists_native_hodge_subsequence_of_given_adapted_frames
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ R : SmoothRiemannianMetric I M)
    (hg : MetricCInfConvergenceOnCompacts g g₀ R) (y : M)
    (b : ℕ → Fin 4 → TangentSpace I y)
    (hON : ∀ n i j, (g n).inner y (b n i) (b n j) = if i = j then 1 else 0)
    (v₀ : TangentSpace I y) (hv : Tendsto (fun n => b n 0) atTop (𝓝 v₀)) :
    ∃ b₀ : Fin 4 → TangentSpace I y, ∃ k : ℕ → ℕ,
      StrictMono k ∧ Tendsto (b ∘ k) atTop (𝓝 b₀) ∧ b₀ 0 = v₀ ∧
      (∀ i j, g₀.inner y (b₀ i) (b₀ j) = if i = j then 1 else 0) ∧
      Tendsto (fun n => pointwiseHorizontalHodgeMatrix (g (k n)) y
        (fun i => b (k n) i.succ)) atTop
        (𝓝 (pointwiseHorizontalHodgeMatrix g₀ y (fun i => b₀ i.succ))) := by
  have hinv := (extChartAt I y).left_inv (mem_extChartAt_source (I := I) y)
  have H := exists_hodge_subsequence_of_given_adapted_frames g g₀ y
    (isOpen_extChartAt_target y) (Subset.refl _)
    (chartGram_mapCInf_of_metricConvergence g g₀ R hg y)
    (mem_extChartAt_target (I := I) y)
  rw [hinv] at H
  exact H b hON v₀ hv

/-- Construct actual adapted orthonormal frames from eventually unit normals.
All frames are orthonormal; equality with the prescribed normal is eventual.
The normal and horizontal Hodge limits are produced on one strict subsequence. -/
theorem exists_eventually_adapted_frame_hodge_subsequence
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ R : SmoothRiemannianMetric I M)
    (hg : MetricCInfConvergenceOnCompacts g g₀ R) (y : M)
    (hdim : Module.finrank ℝ E = 4)
    (v : ℕ → TangentSpace I y) (v₀ : TangentSpace I y)
    (hvunit : ∀ᶠ n in atTop, (g n).inner y (v n) (v n) = 1)
    (hv : Tendsto v atTop (𝓝 v₀)) :
    ∃ b : ℕ → Module.Basis (Fin 4) ℝ (TangentSpace I y),
      ∃ b₀ : Fin 4 → TangentSpace I y, ∃ k : ℕ → ℕ,
      (∀ᶠ n in atTop, b n 0 = v n) ∧
      (∀ n i j, (g n).inner y (b n i) (b n j) = if i = j then 1 else 0) ∧
      StrictMono k ∧ Tendsto (fun n i => b (k n) i) atTop (𝓝 b₀) ∧ b₀ 0 = v₀ ∧
      (∀ i j, g₀.inner y (b₀ i) (b₀ j) = if i = j then 1 else 0) ∧
      Tendsto (fun n => pointwiseHorizontalHodgeMatrix (g (k n)) y
        (fun i => b (k n) i.succ)) atTop
        (𝓝 (pointwiseHorizontalHodgeMatrix g₀ y (fun i => b₀ i.succ))) := by
  classical
  let B := centeredChartTangentBasis (I := I) y
  let index : Fin (Module.finrank ℝ E) := ⟨0, by rw [hdim]; decide⟩
  let w := B index
  have hw : w ≠ 0 := B.ne_zero index
  let u (n : ℕ) : TangentSpace I y := (Real.sqrt ((g n).inner y w w))⁻¹ • w
  have hu (n : ℕ) : (g n).inner y (u n) (u n) = 1 := by
    have hpos : 0 < Real.sqrt ((g n).inner y w w) := Real.sqrt_pos.mpr ((g n).pos y w hw)
    have hsq := Real.sq_sqrt (((g n).pos y w hw).le)
    dsimp only [u]
    rw [metric_smul2]
    calc
      _ = (Real.sqrt ((g n).inner y w w))⁻¹ *
          (Real.sqrt ((g n).inner y w w))⁻¹ * (Real.sqrt ((g n).inner y w w)) ^ 2 := by
        rw [hsq]
      _ = 1 := by field_simp [ne_of_gt hpos]
  let v' (n : ℕ) := if (g n).inner y (v n) (v n) = 1 then v n else u n
  have heq : v' =ᶠ[atTop] v := hvunit.mono (fun n hn => ite_eq_left hn)
  have hv' : Tendsto v' atTop (𝓝 v₀) := hv.congr' heq.symm
  have hunit' (n : ℕ) : (g n).inner y (v' n) (v' n) = 1 := by
    dsimp only [v']
    split_ifs with h
    · exact h
    · exact hu n
  have hinv := (extChartAt I y).left_inv (mem_extChartAt_source (I := I) y)
  have H := exists_adapted_frame_hodge_subsequence_of_chart_convergence g g₀ y hdim
    (isOpen_extChartAt_target y) (Subset.refl _)
    (chartGram_mapCInf_of_metricConvergence g g₀ R hg y)
    (mem_extChartAt_target (I := I) y)
  rw [hinv] at H
  obtain ⟨b, b₀, k, hfirst, hON, hk, hb, hbfirst, hbON, hmatrix⟩ := H v' v₀ hunit' hv'
  refine ⟨b, b₀, k, ?_, hON, hk, hb, hbfirst, hbON, hmatrix⟩
  exact heq.mono (fun n hn => (hfirst n).trans hn)

end RicciFlow.VolumeDichotomy

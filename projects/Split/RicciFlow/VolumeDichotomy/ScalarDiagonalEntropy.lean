/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedSourceNashEntropy
import RicciFlow.Bamler.Entropy.NashScaling
import RicciFlow.Analysis.Heat.Evolving.KernelScaling

/-! # Noncollapse of the actual closed diagonal at every finite comparison scale -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [SigmaCompactSpace N] [T2Space N] [ConnectedSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {B : ClosedBlowupSource (E := E) (N := N)}
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

namespace ClosedPoleSlabTail
variable {n : ℕ} {q h : ℝ} (W : ClosedPoleSlabTail B (2 * scalarSourceDepth n q + 1) 1 zero_le_one)

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] [ConnectedSpace N] in
theorem scalar_physical_time_limit (hq : 0 < q) (s : ℝ) :
    Tendsto (fun j => closedPoleSourceTime B 1 (W.offset+j) + s / W.scalarSourceScale j q)
      atTop (𝓝 B.T) := by
  have hj : Tendsto (fun j : ℕ => W.offset+j) atTop atTop :=
    (strictMono_nat_of_lt_succ fun _ => by omega).tendsto_atTop
  have hc : Tendsto (fun j => (2*s/q-1) / B.scale (W.offset+j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (B.scale_limit.comp hj)
  simp_rw [W.scalar_source_time_eq _ hq]
  simpa only [Function.comp_def, add_zero] using (B.time_limit.comp hj).add hc

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- The entropy on each genuine closed kernel equals that of the original physical
source kernel at the same space and physical times, including both slab endpoints. -/
theorem scalarDiagonalKernel_nash_eq (j : ℕ) (hq : 0 < q) (hh : h ≤ q / 2)
    {s t : ℝ} (hs : s ∈ Icc (-((n : ℝ) + 1)) h) (ht : t ∈ Icc (-((n : ℝ) + 1)) h)
    (hst : s < t) (x : N) :
    let : CompactSpace N := ⟨B.closed⟩
    let b := closedPoleSourceTime B 1 (W.offset+j)
    let c := W.scalarSourceScale j q
    pointedNashEntropy (W.scalarRecanonicalMetric j hq) (W.scalarDiagonalKernel j hq hh) s t x =
      pointedNashEntropy B.flow.family.metric B.interiorKernel (b+s/c) (b+t/c) x := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  let : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)
  let b := closedPoleSourceTime B 1 (W.offset+j)
  let c := W.scalarSourceScale j q
  let φ (r : ℝ) := b+r/c
  have hc : 0 < c := W.scalarSourceScale_pos j hq
  have hφ (r : ℝ) : c*(φ r-b) = r := by dsimp only [φ]; field_simp; ring
  have hst' : φ s < φ t := add_lt_add_right (div_lt_div_of_pos_right hst hc) b
  have ha := W.scalar_source_time_interior (j := j) hq hh le_rfl hs
  have hb := W.scalar_source_time_interior (j := j) hq hh le_rfl ht
  have hK := B.interiorKernel_spec (φ s) ha (φ t) hb hst'.le
  have hreg : Icc (φ s) (φ t) ⊆ Ioo 0 B.T := fun _ hz => ⟨ha.1.trans_le hz.1,hz.2.trans_lt hb.2⟩
  have hg := (nativeRicciFlowOn_of_solutionOn_regular_subset B.flow B.isSolution hreg).locallySmooth
    (φ s) ⟨le_rfl,hst'.le⟩ (φ t) ⟨hst'.le,le_rfl⟩ hst'.le
  have hres := hK.rescaled hst' hg hc b
  rw [hφ,hφ] at hres
  have hchosen := W.scalarDiagonalKernel_spec j hq hh s hs t ht hst.le
  have he := hres.unique hchosen
  have hrow (y : N) : W.scalarDiagonalKernel j hq hh x t y s =
      rescaledKernel (Module.finrank ℝ E) B.interiorKernel c b x t y s :=
    he (show ((t,x),(s,y)) ∈ kernelDomain N s t from ⟨le_rfl,hst,le_rfl⟩)
  have hN := pointedNashEntropy_parabolic_rescale hK le_rfl hst' le_rfl c hc b x
  rw [hφ,hφ] at hN
  change pointedNashEntropy _ _ _ _ _ = pointedNashEntropy _ _ (φ s) (φ t) x
  rw [← hN]
  simp only [pointedNashEntropy,hrow]
  rfl
end ClosedPoleSlabTail

omit [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- A single lower bound for the whole singularity source. At each outer index
every sufficiently late inner row realizes it, simultaneously at all centers
and all pairs of comparison times on the entire growing scalar-normalized slab. -/
theorem exists_uniform_scalar_diagonal_nash_lower (B : ClosedBlowupSource (E := E) (N := N)) :
    let : CompactSpace N := ⟨B.closed⟩
    ∃ L : ℝ, ∀ (n : ℕ) (q h : ℝ) (hq : 0 < q) (hh : h ≤ q/2)
      (W : ClosedPoleSlabTail B (2 * scalarSourceDepth n q + 1) 1 zero_le_one),
      ∀ᶠ j in atTop, ∀ s ∈ Icc (-((n : ℝ) + 1)) h, ∀ t ∈ Icc (-((n : ℝ) + 1)) h, s < t → ∀ x : N,
        L ≤ pointedNashEntropy (W.scalarRecanonicalMetric j hq) (W.scalarDiagonalKernel j hq hh)
          s t x := by
  let : CompactSpace N := ⟨B.closed⟩
  obtain ⟨L,hL⟩ := B.interiorKernel_nash_lower
    (show B.T/2 ∈ Ioo 0 B.T from ⟨half_pos B.T_pos,half_lt_self B.T_pos⟩)
  refine ⟨L,?_⟩
  intro n q h hq hh W
  filter_upwards [(W.scalar_physical_time_limit hq (-((n : ℝ) + 1))).eventually_const_lt
    (half_lt_self B.T_pos)] with j hj
  intro s hs t ht hst x
  rw [W.scalarDiagonalKernel_nash_eq j hq hh hs ht hst x]
  have hc := W.scalarSourceScale_pos j hq
  apply hL
  · exact hj.le.trans (add_le_add_right (div_le_div_of_nonneg_right hs.1 hc.le) _)
  · exact add_lt_add_right (div_lt_div_of_pos_right hst hc) _
  · exact (W.scalar_source_time_interior (j := j) hq hh le_rfl ht).2

end RicciFlow.VolumeDichotomy

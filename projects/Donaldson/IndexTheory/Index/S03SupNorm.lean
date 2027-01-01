import IndexTheory.Index.HermitianH3DefiningSup
import IndexTheory.Index.HermitianSectionH4
import IndexTheory.Index.HermitianSectionH5
import IndexTheory.Index.HermitianSectionH3ClosedRange
import IndexTheory.Index.MetricTwoFormRange4
import IndexTheory.Index.SpinorL2Space4
import Mathlib.Tactic.Linter

/-!
# S03: the sup functional on Codex's completed H3, H4 and H5 sections

For an actual Hermitian bundle over a closed 4-manifold with Codex's defining partition data
`ρ a b ha hb`, `HermitianH3DefiningSup.exists_global_sup_le_H3` gives one constant `K` with
`‖s x‖ ≤ K ‖s‖_{H3}` for every smooth section `s` and every point `x`. This file extends the
smooth sup norm `s ↦ ⨆ x, ‖s x‖` to the completion `H3` (and through `toH3`, `toH4` to `H4`,
`H5`), with no new analysis:

* `supConst` is that constant (`supConst_nonneg`, `norm_le_supConst_mul`);
* `supH3 u := ⨅ s smooth, (⨆ x, ‖s x‖) + K ‖u - s‖_{H3}` (McShane extension of a
  `K`-Lipschitz function from the dense smooth image);
* `supH3_smoothEmbedding : supH3 (s ↦ H3) = ⨆ x, ‖s x‖` (agreement on smooth sections);
* `supH3_nonneg`, `supH3_le : supH3 u ≤ K ‖u‖`, `supH3_le_add : supH3 u ≤ supH3 v + K ‖u - v‖`,
  `continuous_supH3`, `tendsto_iSup_norm` (smooth approximants), the seminorm laws
  `supH3_add_le`, `supH3_smul`, `supH3_neg`, `supH3_zero`;
* `supH4 u := supH3 (toH3 u)` and `supH5 u := supH4 (toH4 u)` (agreement, nonnegativity, the
  H4/H5 → C⁰ bounds, Lipschitz bound and continuity; use the `supH3` laws on `toH3 u` for the
  seminorm laws).

The same `supH3` applies to every Codex bundle with these instances: the chiral spinor bundles
`C.positiveCore.Fiber`, `C.negativeCore.Fiber` and the C6 bundle `(complexCore C).Fiber` (see
`S03SupSpinor`).
-/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.S03Sup
open Bundle MeasureTheory Filter Set
open HermitianSectionL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)

theorem finrank_E4 : Module.finrank ℝ E4 = 4 := by simp

section McShane
variable {S X : Type*} [AddCommGroup S] [Module ℂ S] [NormedAddCommGroup X] [Module ℂ X]

/-- The McShane extension of `f : S → ℝ` along `e : S →ₗ[ℂ] X` with constant `K`:
`u ↦ ⨅ s, f s + K ‖u - e s‖`. -/
def mcShane (e : S →ₗ[ℂ] X) (f : S → ℝ) (K : ℝ) (u : X) : ℝ := ⨅ s, f s + K * ‖u - e s‖

variable {e : S →ₗ[ℂ] X} {f : S → ℝ} {K : ℝ}

theorem mcShane_le (hf : ∀ s, 0 ≤ f s) (hK : 0 ≤ K) (u : X) (s : S) :
    mcShane e f K u ≤ f s + K * ‖u - e s‖ :=
  ciInf_le ⟨0, by
    rintro _ ⟨t, rfl⟩
    exact add_nonneg (hf t) (mul_nonneg hK (norm_nonneg _))⟩ s

theorem mcShane_nonneg (hf : ∀ s, 0 ≤ f s) (hK : 0 ≤ K) (u : X) : 0 ≤ mcShane e f K u :=
  Real.iInf_nonneg fun s => add_nonneg (hf s) (mul_nonneg hK (norm_nonneg _))

theorem mcShane_apply (hf : ∀ s, 0 ≤ f s) (hK : 0 ≤ K)
    (hlip : ∀ s t, f s ≤ f t + K * ‖e s - e t‖) (s : S) : mcShane e f K (e s) = f s := by
  apply le_antisymm
  · have h := mcShane_le (e := e) hf hK (e s) s
    rwa [sub_self, norm_zero, mul_zero, add_zero] at h
  · exact le_ciInf fun t => hlip s t

theorem mcShane_le_add (hf : ∀ s, 0 ≤ f s) (hK : 0 ≤ K) (u v : X) :
    mcShane e f K u ≤ mcShane e f K v + K * ‖u - v‖ := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun s => ?_
  have h := mcShane_le (e := e) hf hK u s
  have ht : ‖u - e s‖ ≤ ‖v - e s‖ + ‖u - v‖ := by
    calc ‖u - e s‖ = ‖(v - e s) + (u - v)‖ := by rw [sub_add_sub_cancel']
      _ ≤ _ := norm_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left ht hK]

theorem abs_mcShane_sub_le (hf : ∀ s, 0 ≤ f s) (hK : 0 ≤ K) (u v : X) :
    |mcShane e f K u - mcShane e f K v| ≤ K * ‖u - v‖ := by
  have h1 := mcShane_le_add (e := e) hf hK u v
  have h2 := mcShane_le_add (e := e) hf hK v u
  rw [norm_sub_rev] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem continuous_mcShane (hf : ∀ s, 0 ≤ f s) (hK : 0 ≤ K) : Continuous (mcShane e f K) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨K, hK⟩) fun u v => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_mcShane_sub_le hf hK u v

theorem mcShane_le_norm (hf : ∀ s, 0 ≤ f s) (hK : 0 ≤ K) (h0 : f 0 = 0) (u : X) :
    mcShane e f K u ≤ K * ‖u‖ := by
  have h := mcShane_le (e := e) hf hK u 0
  rwa [h0, zero_add, map_zero, sub_zero] at h

theorem mcShane_add_le (hf : ∀ s, 0 ≤ f s) (hK : 0 ≤ K)
    (hlip : ∀ s t, f s ≤ f t + K * ‖e s - e t‖) (hd : DenseRange e)
    (hadd : ∀ s t, f (s + t) ≤ f s + f t) (u v : X) :
    mcShane e f K (u + v) ≤ mcShane e f K u + mcShane e f K v := by
  have hc := continuous_mcShane (e := e) hf hK
  refine hd.induction_on₂ (p := fun u v => mcShane e f K (u + v) ≤
      mcShane e f K u + mcShane e f K v) ?_ ?_ u v
  · exact isClosed_le (hc.comp (continuous_fst.add continuous_snd))
      ((hc.comp continuous_fst).add (hc.comp continuous_snd))
  · intro s t
    rw [← map_add, mcShane_apply hf hK hlip, mcShane_apply hf hK hlip, mcShane_apply hf hK hlip]
    exact hadd s t

theorem mcShane_smul (hf : ∀ s, 0 ≤ f s) (hK : 0 ≤ K)
    (hlip : ∀ s t, f s ≤ f t + K * ‖e s - e t‖) (hd : DenseRange e) (c : ℂ)
    (hcont : Continuous fun u : X => c • u) (hsmul : ∀ s, f (c • s) = ‖c‖ * f s) (u : X) :
    mcShane e f K (c • u) = ‖c‖ * mcShane e f K u := by
  have hc := continuous_mcShane (e := e) hf hK
  refine hd.induction_on (p := fun u => mcShane e f K (c • u) = ‖c‖ * mcShane e f K u) u ?_ ?_
  · exact isClosed_eq (hc.comp hcont) (continuous_const.mul hc)
  · intro s
    rw [← map_smul, mcShane_apply hf hK hlip, mcShane_apply hf hK hlip]
    exact hsmul s

theorem mcShane_neg (hf : ∀ s, 0 ≤ f s) (hK : 0 ≤ K)
    (hlip : ∀ s t, f s ≤ f t + K * ‖e s - e t‖) (hd : DenseRange e)
    (hneg : ∀ s, f (-s) = f s) (u : X) : mcShane e f K (-u) = mcShane e f K u := by
  have hc := continuous_mcShane (e := e) hf hK
  refine hd.induction_on (p := fun u => mcShane e f K (-u) = mcShane e f K u) u ?_ ?_
  · exact isClosed_eq (hc.comp continuous_neg) hc
  · intro s
    rw [← map_neg, mcShane_apply hf hK hlip, mcShane_apply hf hK hlip]
    exact hneg s

/-- A Lipschitz functional stays Lipschitz after a contraction. -/
theorem comp_le_add {Y : Type*} [NormedAddCommGroup Y] [Module ℂ Y]
    (Φ : Y → ℝ) (hK : 0 ≤ K) (hΦ : ∀ u v, Φ u ≤ Φ v + K * ‖u - v‖)
    (φ : X →ₗ[ℂ] Y) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (u v : X) :
    Φ (φ u) ≤ Φ (φ v) + K * ‖u - v‖ := by
  have h := hΦ (φ u) (φ v)
  rw [← map_sub] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hφ _) hK))

end McShane

section Generic
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E4 H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

local notation "S2" => SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)
local notation "Z3" => HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb
local notation "e3" => HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb
local notation "sec" => toSection (F := F) (V := V) I (riemannianVolumeMeasure I M g)

/-- The constant of `HermitianH3DefiningSup.exists_global_sup_le_H3`: the original H3 norm
controls the pointwise norm of every smooth section. -/
def supConst : ℝ :=
  (HermitianH3DefiningSup.exists_global_sup_le_H3 (F := F) (V := V) I g ρ a b ha hb
    finrank_E4).choose

theorem supConst_nonneg : 0 ≤ supConst (F := F) (V := V) I g ρ a b ha hb :=
  (HermitianH3DefiningSup.exists_global_sup_le_H3 (F := F) (V := V) I g ρ a b ha hb
    finrank_E4).choose_spec.1

/-- The H3 → C⁰ bound for smooth sections, with the constant `supConst`. -/
theorem norm_le_supConst_mul (s : S2) (x : M) :
    ‖sec s x‖ ≤ supConst (F := F) (V := V) I g ρ a b ha hb * ‖e3 s‖ :=
  (HermitianH3DefiningSup.exists_global_sup_le_H3 (F := F) (V := V) I g ρ a b ha hb
    finrank_E4).choose_spec.2 s x

omit [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [∀ x, InnerProductSpace ℂ (V x)] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
  [I.Boundaryless] [UnitaryAtlas F V] in
private theorem sec_sub (s t : S2) (x : M) : sec (s - t) x = sec s x - sec t x := rfl

omit [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [∀ x, Module ℝ (V x)]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] [I.Boundaryless] in
/-- The pointwise norm of a smooth section is continuous. -/
theorem continuous_norm_sec (s : S2) : Continuous fun x => ‖sec s x‖ :=
  HermitianSectionLocalL2.continuous_norm_section (sec s).contMDiff.continuous

omit [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [∀ x, Module ℝ (V x)]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] [I.Boundaryless] in
theorem bddAbove_norm (s : S2) : BddAbove (Set.range fun x => ‖sec s x‖) :=
  (isCompact_range (continuous_norm_sec I g s)).bddAbove

omit [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [I.Boundaryless] [UnitaryAtlas F V] in
theorem iSup_norm_nonneg (s : S2) : 0 ≤ ⨆ x, ‖sec s x‖ :=
  Real.iSup_nonneg fun _ => norm_nonneg _

omit [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [∀ x, Module ℝ (V x)]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] [I.Boundaryless] in
theorem norm_le_iSup_norm (s : S2) (x : M) : ‖sec s x‖ ≤ ⨆ y, ‖sec s y‖ :=
  le_ciSup (bddAbove_norm I g s) x

theorem iSup_norm_le (s : S2) :
    (⨆ x, ‖sec s x‖) ≤ supConst (F := F) (V := V) I g ρ a b ha hb * ‖e3 s‖ :=
  Real.iSup_le (fun x => norm_le_supConst_mul I g ρ a b ha hb s x)
    (mul_nonneg (supConst_nonneg I g ρ a b ha hb) (norm_nonneg _))

/-- The smooth sup norm is `supConst`-Lipschitz for the H3 norm. -/
theorem iSup_norm_le_add (s t : S2) :
    (⨆ x, ‖sec s x‖) ≤ (⨆ x, ‖sec t x‖) +
      supConst (F := F) (V := V) I g ρ a b ha hb * ‖e3 s - e3 t‖ := by
  have hK := supConst_nonneg I g ρ a b ha hb
  refine Real.iSup_le (fun x => ?_)
    (add_nonneg (iSup_norm_nonneg I g t) (mul_nonneg hK (norm_nonneg _)))
  have h1 := norm_sub_norm_le (sec s x) (sec t x)
  have h1' : ‖sec (s - t) x‖ = ‖sec s x - sec t x‖ := congrArg norm (sec_sub I g s t x)
  have h2 := norm_le_iSup_norm I g t x
  have h3 : ‖sec (s - t) x‖ ≤ supConst (F := F) (V := V) I g ρ a b ha hb * ‖e3 s - e3 t‖ :=
    (norm_le_supConst_mul I g ρ a b ha hb (s - t) x).trans_eq
      (congrArg (fun z => supConst (F := F) (V := V) I g ρ a b ha hb * ‖z‖) (map_sub _ s t))
  linarith

omit [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I] [I.Boundaryless] in
theorem iSup_norm_add_le (s t : S2) :
    (⨆ x, ‖sec (s + t) x‖) ≤ (⨆ x, ‖sec s x‖) + ⨆ x, ‖sec t x‖ := by
  refine Real.iSup_le (fun x => ?_) (add_nonneg (iSup_norm_nonneg I g s) (iSup_norm_nonneg I g t))
  have he : sec (s + t) x = sec s x + sec t x := rfl
  calc ‖sec (s + t) x‖ = ‖sec s x + sec t x‖ := congrArg norm he
    _ ≤ ‖sec s x‖ + ‖sec t x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (norm_le_iSup_norm I g s x) (norm_le_iSup_norm I g t x)

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] [I.Boundaryless] [UnitaryAtlas F V] in
theorem iSup_norm_smul (c : ℂ) (s : S2) :
    (⨆ x, ‖sec (c • s) x‖) = ‖c‖ * ⨆ x, ‖sec s x‖ := by
  have he : (fun x => ‖sec (c • s) x‖) = fun x => ‖c‖ * ‖sec s x‖ := by
    funext x
    have hx : sec (c • s) x = c • sec s x := rfl
    rw [hx, norm_smul]
  rw [he, Real.mul_iSup_of_nonneg (norm_nonneg c)]

omit [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [∀ x, InnerProductSpace ℂ (V x)] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
  [I.Boundaryless] [UnitaryAtlas F V] in
theorem iSup_norm_neg (s : S2) : (⨆ x, ‖sec (-s) x‖) = ⨆ x, ‖sec s x‖ := by
  have he : (fun x => ‖sec (-s) x‖) = fun x => ‖sec s x‖ := by
    funext x
    have hx : sec (-s) x = -sec s x := rfl
    rw [hx, norm_neg]
  rw [he]

omit [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [∀ x, InnerProductSpace ℂ (V x)] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
  [I.Boundaryless] [UnitaryAtlas F V] in
theorem iSup_norm_zero : (⨆ x, ‖sec (0 : S2) x‖) = 0 := by
  have he : (fun x => ‖sec (0 : S2) x‖) = fun _ => (0 : ℝ) := by
    funext x
    have hx : sec (0 : S2) x = 0 := rfl
    rw [hx, norm_zero]
  rw [he, Real.iSup_const_zero]

/-- **The sup functional on the completed H3.** The McShane extension of the smooth sup norm
`s ↦ ⨆ x, ‖s x‖` from the dense smooth image, with Lipschitz constant `supConst`. -/
def supH3 (u : Z3) : ℝ :=
  mcShane e3 (fun s : S2 => ⨆ x, ‖sec s x‖) (supConst (F := F) (V := V) I g ρ a b ha hb) u

/-- **Agreement with the smooth sup norm.** -/
theorem supH3_smoothEmbedding (s : S2) :
    supH3 I g ρ a b ha hb (e3 s) = ⨆ x, ‖sec s x‖ :=
  mcShane_apply (e := e3) (f := fun s : S2 => ⨆ x, ‖sec s x‖)
    (K := supConst (F := F) (V := V) I g ρ a b ha hb) (fun s => iSup_norm_nonneg I g s)
    (supConst_nonneg I g ρ a b ha hb) (iSup_norm_le_add I g ρ a b ha hb) s

theorem supH3_nonneg (u : Z3) : 0 ≤ supH3 I g ρ a b ha hb u :=
  mcShane_nonneg (e := e3) (f := fun s : S2 => ⨆ x, ‖sec s x‖)
    (K := supConst (F := F) (V := V) I g ρ a b ha hb) (fun s => iSup_norm_nonneg I g s)
    (supConst_nonneg I g ρ a b ha hb) u

/-- The pointwise norm of a smooth section is bounded by `supH3` of its H3 image. -/
theorem norm_le_supH3 (s : S2) (x : M) : ‖sec s x‖ ≤ supH3 I g ρ a b ha hb (e3 s) :=
  (norm_le_iSup_norm I g s x).trans_eq (supH3_smoothEmbedding I g ρ a b ha hb s).symm

/-- `supH3` is `supConst`-Lipschitz for the H3 norm. -/
theorem supH3_le_add (u v : Z3) :
    supH3 I g ρ a b ha hb u ≤
      supH3 I g ρ a b ha hb v + supConst (F := F) (V := V) I g ρ a b ha hb * ‖u - v‖ :=
  mcShane_le_add (e := e3) (f := fun s : S2 => ⨆ x, ‖sec s x‖)
    (K := supConst (F := F) (V := V) I g ρ a b ha hb) (fun s => iSup_norm_nonneg I g s)
    (supConst_nonneg I g ρ a b ha hb) u v

theorem abs_supH3_sub_le (u v : Z3) :
    |supH3 I g ρ a b ha hb u - supH3 I g ρ a b ha hb v| ≤
      supConst (F := F) (V := V) I g ρ a b ha hb * ‖u - v‖ :=
  abs_mcShane_sub_le (e := e3) (f := fun s : S2 => ⨆ x, ‖sec s x‖)
    (K := supConst (F := F) (V := V) I g ρ a b ha hb) (fun s => iSup_norm_nonneg I g s)
    (supConst_nonneg I g ρ a b ha hb) u v

/-- **The H3 → C⁰ bound** on the whole completion. -/
theorem supH3_le (u : Z3) :
    supH3 I g ρ a b ha hb u ≤ supConst (F := F) (V := V) I g ρ a b ha hb * ‖u‖ :=
  mcShane_le_norm (e := e3) (f := fun s : S2 => ⨆ x, ‖sec s x‖)
    (K := supConst (F := F) (V := V) I g ρ a b ha hb) (fun s => iSup_norm_nonneg I g s)
    (supConst_nonneg I g ρ a b ha hb) (iSup_norm_zero I g) u

theorem continuous_supH3 : Continuous (supH3 I g ρ a b ha hb) :=
  continuous_mcShane (e := e3) (f := fun s : S2 => ⨆ x, ‖sec s x‖)
    (K := supConst (F := F) (V := V) I g ρ a b ha hb) (fun s => iSup_norm_nonneg I g s)
    (supConst_nonneg I g ρ a b ha hb)

/-- Smooth approximants: the smooth sup norms converge to `supH3` of the H3 limit. -/
theorem tendsto_iSup_norm {s : ℕ → S2} {u : Z3}
    (h : Tendsto (fun n => e3 (s n)) atTop (𝓝 u)) :
    Tendsto (fun n => ⨆ x, ‖sec (s n) x‖) atTop (𝓝 (supH3 I g ρ a b ha hb u)) :=
  (((continuous_supH3 I g ρ a b ha hb).tendsto u).comp h).congr fun n =>
    supH3_smoothEmbedding I g ρ a b ha hb (s n)

/-- The triangle inequality, by density of the smooth image. -/
theorem supH3_add_le (u v : Z3) :
    supH3 I g ρ a b ha hb (u + v) ≤ supH3 I g ρ a b ha hb u + supH3 I g ρ a b ha hb v :=
  mcShane_add_le (e := e3) (f := fun s : S2 => ⨆ x, ‖sec s x‖)
    (K := supConst (F := F) (V := V) I g ρ a b ha hb) (fun s => iSup_norm_nonneg I g s)
    (supConst_nonneg I g ρ a b ha hb) (iSup_norm_le_add I g ρ a b ha hb)
    (HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb)
    (iSup_norm_add_le I g) u v

/-- Absolute homogeneity for complex scalars, by density of the smooth image. -/
theorem supH3_smul (c : ℂ) (u : Z3) :
    supH3 I g ρ a b ha hb (c • u) = ‖c‖ * supH3 I g ρ a b ha hb u :=
  mcShane_smul (e := e3) (f := fun s : S2 => ⨆ x, ‖sec s x‖)
    (K := supConst (F := F) (V := V) I g ρ a b ha hb) (fun s => iSup_norm_nonneg I g s)
    (supConst_nonneg I g ρ a b ha hb) (iSup_norm_le_add I g ρ a b ha hb)
    (HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb) c
    (continuous_const_smul c) (iSup_norm_smul I g c) u

theorem supH3_neg (u : Z3) : supH3 I g ρ a b ha hb (-u) = supH3 I g ρ a b ha hb u :=
  mcShane_neg (e := e3) (f := fun s : S2 => ⨆ x, ‖sec s x‖)
    (K := supConst (F := F) (V := V) I g ρ a b ha hb) (fun s => iSup_norm_nonneg I g s)
    (supConst_nonneg I g ρ a b ha hb) (iSup_norm_le_add I g ρ a b ha hb)
    (HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb)
    (iSup_norm_neg I g) u

theorem supH3_sub_le (u v : Z3) :
    supH3 I g ρ a b ha hb (u - v) ≤ supH3 I g ρ a b ha hb u + supH3 I g ρ a b ha hb v :=
  ((congrArg (supH3 I g ρ a b ha hb) (sub_eq_add_neg u v)).trans_le
    (supH3_add_le I g ρ a b ha hb u (-v))).trans_eq
      (congrArg (supH3 I g ρ a b ha hb u + ·) (supH3_neg I g ρ a b ha hb v))

theorem supH3_zero : supH3 I g ρ a b ha hb (0 : Z3) = 0 :=
  le_antisymm ((supH3_le I g ρ a b ha hb 0).trans_eq
    (by rw [norm_zero, mul_zero])) (supH3_nonneg I g ρ a b ha hb 0)

section H4
local notation "Z3'" => HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb
local notation "Z4" => HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb
local notation "e4" => HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb
local notation "t3" => HermitianSectionH4.toH3 (F := F) (V := V) I g ρ a b ha hb

/-- The sup functional on the completed H4, through the literal projection to H3. -/
def supH4 (u : Z4) : ℝ := supH3 I g ρ a b ha hb (t3 u)

theorem supH4_def (u : Z4) : supH4 I g ρ a b ha hb u = supH3 I g ρ a b ha hb (t3 u) := rfl

theorem supH4_smoothEmbedding (s : S2) :
    supH4 I g ρ a b ha hb (e4 s) = ⨆ x, ‖sec s x‖ :=
  supH3_smoothEmbedding I g ρ a b ha hb s

theorem supH4_nonneg (u : Z4) : 0 ≤ supH4 I g ρ a b ha hb u := supH3_nonneg I g ρ a b ha hb _

theorem supH4_le (u : Z4) :
    supH4 I g ρ a b ha hb u ≤ supConst (F := F) (V := V) I g ρ a b ha hb * ‖u‖ :=
  (supH3_le I g ρ a b ha hb _).trans (mul_le_mul_of_nonneg_left
    (HermitianSectionH4.toH3_norm_le I g ρ a b ha hb u) (supConst_nonneg I g ρ a b ha hb))

theorem supH4_le_add (u v : Z4) :
    supH4 I g ρ a b ha hb u ≤
      supH4 I g ρ a b ha hb v + supConst (F := F) (V := V) I g ρ a b ha hb * ‖u - v‖ :=
  comp_le_add (supH3 I g ρ a b ha hb) (supConst_nonneg I g ρ a b ha hb)
    (supH3_le_add I g ρ a b ha hb) (t3 : Z4 →ₗ[ℂ] Z3')
    (HermitianSectionH4.toH3_norm_le I g ρ a b ha hb) u v

theorem continuous_supH4 : Continuous (supH4 I g ρ a b ha hb) :=
  (continuous_supH3 I g ρ a b ha hb).comp (t3).continuous

theorem tendsto_iSup_norm_H4 {s : ℕ → S2} {u : Z4}
    (h : Tendsto (fun n => e4 (s n)) atTop (𝓝 u)) :
    Tendsto (fun n => ⨆ x, ‖sec (s n) x‖) atTop (𝓝 (supH4 I g ρ a b ha hb u)) :=
  tendsto_iSup_norm I g ρ a b ha hb (((t3).continuous.tendsto u).comp h)
end H4

section H5
local notation "Z5" => HermitianSectionH5.H5 (F := F) (V := V) I g ρ a b ha hb
local notation "e5" => HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb
local notation "t4" => HermitianSectionH5.toH4 (F := F) (V := V) I g ρ a b ha hb

/-- The sup functional on the completed H5, through the literal projection to H4. -/
def supH5 (u : Z5) : ℝ := supH4 I g ρ a b ha hb (t4 u)

theorem supH5_def (u : Z5) : supH5 I g ρ a b ha hb u = supH4 I g ρ a b ha hb (t4 u) := rfl

theorem supH5_smoothEmbedding (s : S2) :
    supH5 I g ρ a b ha hb (e5 s) = ⨆ x, ‖sec s x‖ :=
  supH3_smoothEmbedding I g ρ a b ha hb s

theorem supH5_nonneg (u : Z5) : 0 ≤ supH5 I g ρ a b ha hb u := supH3_nonneg I g ρ a b ha hb _

theorem supH5_le (u : Z5) :
    supH5 I g ρ a b ha hb u ≤ supConst (F := F) (V := V) I g ρ a b ha hb * ‖u‖ :=
  (supH4_le I g ρ a b ha hb _).trans (mul_le_mul_of_nonneg_left
    (HermitianSectionH5.toH4_norm_le I g ρ a b ha hb u) (supConst_nonneg I g ρ a b ha hb))

theorem continuous_supH5 : Continuous (supH5 I g ρ a b ha hb) :=
  (continuous_supH4 I g ρ a b ha hb).comp (t4).continuous
end H5

end Generic

section Literal
/-! ### Codex's literal carriers: chiral spinors and the C6 bundle -/
open Spin4 MetricComplexTwoForm4 MetricTwoFormRange4 HermitianSectionH3ClosedRange
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NormedAddCommGroup C6 :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 6)))
private local instance : InnerProductSpace ℂ C6 :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 6)))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance exteriorFiberNormed : ∀ x, NormedAddCommGroup ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberNormedAddCommGroup C x
private local instance exteriorFiberInner : ∀ x, InnerProductSpace ℂ ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberInnerProductSpace C x
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "P3" => HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "P4" => HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "P5" => HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "N3" => HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber)
  I g ρ a b ha hb
local notation "N4" => HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
  I g ρ a b ha hb

/-- Positive H3 spinors: `supH3 ψ ≤ K ‖ψ‖_{H3}`. -/
theorem exists_positive_supH3_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : P3, supH3 I g ρ a b ha hb ψ ≤ K * ‖ψ‖ :=
  ⟨_, supConst_nonneg I g ρ a b ha hb, supH3_le I g ρ a b ha hb⟩

/-- Positive H4 spinors (the literal S03 spinor carrier): `supH4 ψ ≤ K ‖ψ‖_{H4}`. -/
theorem exists_positive_supH4_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : P4, supH4 I g ρ a b ha hb ψ ≤ K * ‖ψ‖ :=
  ⟨_, supConst_nonneg I g ρ a b ha hb, supH4_le I g ρ a b ha hb⟩

/-- Positive H5 spinors: `supH5 ψ ≤ K ‖ψ‖_{H5}`. -/
theorem exists_positive_supH5_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : P5, supH5 I g ρ a b ha hb ψ ≤ K * ‖ψ‖ :=
  ⟨_, supConst_nonneg I g ρ a b ha hb, supH5_le I g ρ a b ha hb⟩

/-- Negative H3 spinors (the literal Dirac target): `supH3 φ ≤ K ‖φ‖_{H3}`. -/
theorem exists_negative_supH3_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ φ : N3, supH3 I g ρ a b ha hb φ ≤ K * ‖φ‖ :=
  ⟨_, supConst_nonneg I g ρ a b ha hb, supH3_le I g ρ a b ha hb⟩

/-- Negative H4 spinors: `supH4 φ ≤ K ‖φ‖_{H4}`. -/
theorem exists_negative_supH4_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ φ : N4, supH4 I g ρ a b ha hb φ ≤ K * ‖φ‖ :=
  ⟨_, supConst_nonneg I g ρ a b ha hb, supH4_le I g ρ a b ha hb⟩

/-- **The C6 sup bound.** Every section in the literal imaginary-self-dual H3 range (the
curvature value `η` of S03) has `supH3 η ≤ K ‖η‖_{H3}`, with one constant. -/
theorem exists_c6_supH3_le :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ η : allChartRange (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb imaginarySelfDual,
        supH3 I g ρ a b ha hb
            (η : HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb) ≤
          K * ‖(η : HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb)‖ :=
  ⟨_, supConst_nonneg I g ρ a b ha hb, fun η => supH3_le I g ρ a b ha hb η.1⟩

end Literal

end IndexTheory.Index.S03Sup
#lint- only unusedArguments simpNF checkType synTaut

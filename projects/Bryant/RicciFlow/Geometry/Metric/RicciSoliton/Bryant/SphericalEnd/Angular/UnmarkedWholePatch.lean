/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedWholeLink

/-! # Reading full-slab height and axial speed on a compact angular disk -/

open Set Filter Manifold Metric Function
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
noncomputable section
namespace BryantBlueprint.SphericalEnd

section Slice
variable {A E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth convergence on a neighborhood gives the two whole-collar tests
on any compact disk. Axial speed is the derivative of the actual physical
potential on the vertical line through each parameter. -/
theorem signedSlab_of_smooth_chart {F : ℕ → A × ℝ → ℝ} (a : E → A)
    (K : Set E) (hK : IsCompact K) {D : Set (E × ℝ)} (hD : IsOpen D)
    (him : K ×ˢ Icc (-1 : ℝ) 1 ⊆ D) {t : ℝ}
    (h : MapCInfConvergenceOnCompacts D (fun n z => F n (a z.1, z.2)) (fun z => t * z.2))
    (hs : ∀ n, ContDiffOn ℝ ∞ (fun z : E × ℝ => F n (a z.1, z.2)) D) :
    SignedSlabConvergence F a K t := by
  let T := K ×ˢ Icc (-1 : ℝ) 1
  let u := fun n (z : E × ℝ) => F n (a z.1, z.2)
  let L := t • ContinuousLinearMap.snd ℝ E ℝ
  have hT := hK.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  refine ⟨tendstoUniformlyOn_of_cPConvergence (h T hT him 0), ?_⟩
  have hlim : (fun z : E × ℝ => t * z.2) = ⇑L := rfl
  rw [hlim] at h
  have hdf := MapCInfConvergenceOnCompacts.fderivOn hD h hs L.contDiff.contDiffOn
  have hd := tendstoUniformlyOn_of_cPConvergence (hdf T hT him 0)
  let read := ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))
  have hread := read.uniformContinuous.comp_tendstoUniformlyOn hd
  have heq (n : ℕ) (z : E × ℝ) (hz : z ∈ T) :
      slabAxisDerivative (F n) (a z.1,z.2) = fderiv ℝ (u n) z (0, 1) := by
    have hline : HasDerivAt (fun r : ℝ => (z.1, r)) (0, 1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    have hdiff : DifferentiableAt ℝ (u n) (z.1, z.2) :=
      ((hs n).contDiffAt (hD.mem_nhds (him hz))).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt z.2 hline).deriv
  rw [Metric.tendstoUniformlyOn_iff] at hread ⊢
  intro ε hε
  filter_upwards [hread ε hε] with n hn z hz
  rw [heq n z hz]
  have H := hn z hz
  change dist (fderiv ℝ (⇑L) z (0,1)) (fderiv ℝ (u n) z (0,1)) < ε at H
  rwa [L.fderiv, show L (0,1) = t by simp [L]] at H

end Slice

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E₃ × ℝ
local notation "J" => 𝓘(ℝ, V)
local notation "JP" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "I₃" => 𝓡 3
local notation "S" => BryantLaw.RoundLink
private local instance : Fact (Module.finrank ℝ BryantLaw.LinkAmbient = 3 + 1) := ⟨by simp⟩

/-- A bounded axial parametrization keeps a whole Euclidean model chart in
the domain of each strong spatial embedding. -/
theorem compressedRoundPatch_local (a : E₃ → S) (ha : IsLocalDiffeomorph I₃ I₃ ∞ a)
    (β : ℝ → ℝ) (hβ : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ β) :
    IsLocalDiffeomorph J JP ∞ (fun z : V => (a z.1, β z.2)) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  intro z
  obtain ⟨d, hd, hd'⟩ := ha z.1
  obtain ⟨v, hv, hv'⟩ := hβ z.2
  let D : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) JP V (S × ℝ) ∞ := {
    toPartialEquiv := d.toPartialEquiv.prod v.toPartialEquiv
    open_source := d.open_source.prod v.open_source
    open_target := d.open_target.prod v.open_target
    contMDiffOn_toFun :=
      (d.contMDiffOn_toFun.comp contMDiff_fst.contMDiffOn (fun _ hx => hx.1)).prodMk
        (v.contMDiffOn_toFun.comp contMDiff_snd.contMDiffOn (fun _ hx => hx.2))
    contMDiffOn_invFun :=
      (d.contMDiffOn_invFun.comp contMDiff_fst.contMDiffOn (fun _ hx => hx.1)).prodMk
        (v.contMDiffOn_invFun.comp contMDiff_snd.contMDiffOn (fun _ hx => hx.2)) }
  exact ⟨D, ⟨hd, hv⟩, fun w hw => Prod.ext (hd' hw.1) (hv' hw.2)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Spatially scaled height measured in the common whole-link embedding. -/
def markedSlabHeight (f : C^∞⟮I₄, M; ℝ⟯) (Φ : ℕ → PartialDiffeomorph JP I₄ (S × ℝ) M ∞)
    (q : S) (c : ℕ → ℝ) (n : ℕ) (z : S × ℝ) : ℝ := c n * (f (Φ n z) - f (Φ n (q, 0)))

omit [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] in
/-- Local diffeomorphism into the physical manifold furnished by the smooth
marked embedding on the compressed image. -/
theorem markedCompressedChart_local (a : E₃ → S) (ha : IsLocalDiffeomorph I₃ I₃ ∞ a)
    (β : ℝ → ℝ) (hβ : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ β) (Φ : PartialDiffeomorph JP I₄ (S × ℝ) M ∞)
    (hd : ∀ z : V, (a z.1, β z.2) ∈ Φ.source) :
    IsLocalDiffeomorph J I₄ ∞ (fun z : V => Φ (a z.1, β z.2)) :=
  fun z => IsLocalDiffeomorphAt.comp (K := I₄) (M := V) (N := S × ℝ) (P := M)
    (compressedRoundPatch_local a ha β hβ z) (Φ.isLocalDiffeomorphAt JP I₄ ∞ (hd z))

/-- In an angular parametrization centered at the common basepoint, all ordinary
spatial derivatives of the normalized potential converge on a buffered disk. -/
theorem exists_smooth_signed_patch_of_spatial_metric
    (hs : SteadySolitonEquations g f) (Φ : ℕ → PartialDiffeomorph JP I₄ (S × ℝ) M ∞)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hc₀ : Tendsto c atTop (𝓝 0))
    (a : E₃ → S) (ha : IsLocalDiffeomorph I₃ I₃ ∞ a) (q : S) (hq : a 0 = q)
    (β : ℝ → ℝ) (hβ : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ β) (hfix : EqOn β id (Icc (-3 : ℝ) 3))
    (hdom : ∀ n (z : V), (a z.1, β z.2) ∈ (Φ n).source)
    (r : ℝ) (hr : 0 < r) (k : ℝ) (hk : 0 < k)
    (hg : ∀ i j, MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-3 : ℝ) 3)
      (fun n => chartGramOnE (spatialChartMetric g (c n) (hc n) (fun z : V => Φ n (a z.1, β z.2))
        (markedCompressedChart_local a ha β hβ (Φ n) (hdom n))) 0 i j)
      (chartGramOnE (roundPatchMetric k hk a ha) 0 i j)) :
    let D := interior ((closedBall (0 : E₃) (r+1)) ×ˢ Icc (-2 : ℝ) 2)
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ t, (t = 1 ∨ t = -1) ∧
      MapCInfConvergenceOnCompacts D
        (fun n (z : V) => markedSlabHeight f Φ q c (σ n) (a z.1, z.2)) (fun z => t*z.2) ∧
      ∀ n, ContDiffOn ℝ ∞ (fun z : V => markedSlabHeight f Φ q c (σ n) (a z.1, z.2)) D := by
  let U : Set V := univ ×ˢ Ioo (-3 : ℝ) 3
  let K := (closedBall (0 : E₃) (r+1)) ×ˢ Icc (-2 : ℝ) 2
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKU : K ⊆ U := fun _ hz => ⟨mem_univ _, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hconv : Convex ℝ K := (convex_closedBall ..).prod (convex_Icc ..)
  let ψ := fun n (z : V) => Φ n (a z.1, β z.2)
  have hψ n : IsLocalDiffeomorph J I₄ ∞ (ψ n) := markedCompressedChart_local a ha β hβ _ (hdom n)
  let u := fun n => spatialChartPotential f (c n) (ψ n) (hψ n)
  have heq (n : ℕ) : EqOn (fun z : V => markedSlabHeight f Φ q c n (a z.1, z.2)) (u n) U := by
    intro z hz
    change c n * (f (Φ n (a z.1, z.2)) - f (Φ n (q, 0))) =
      c n * (f (Φ n (a z.1, β z.2)) - f (Φ n (a 0, β 0)))
    rw [hq, hfix (show (0 : ℝ) ∈ Icc (-3 : ℝ) 3 by norm_num), hfix (Ioo_subset_Icc_self hz.2)]
    rfl
  have H (x : V) := roundPatch_axis k hk a ha x
  obtain ⟨σ, hσ, t, ht, hlim⟩ := exists_signed_spatialChartPotential hs hU hK hKU hconv
    (show (0 : V) ∈ K by exact ⟨mem_closedBall_self (by linarith), by norm_num⟩)
    c hc hc₀ ψ hψ (roundPatchMetric k hk a ha) hg (fun x _ => (H x).1) (fun x _ => (H x).2.1)
    (fun x _ => (H x).2.2)
  refine ⟨σ, hσ, t, ht, hlim.congr isOpen_interior
    (fun n => (heq (σ n)).mono (interior_subset.trans hKU)) (fun _ _ => rfl), ?_⟩
  exact fun n => (u (σ n)).contMDiff.contDiff.contDiffOn.congr
    ((heq (σ n)).mono (interior_subset.trans hKU))

/-- Compile metric-only convergence on one stereographic cylinder patch down to
uniform physical height and physical axial derivative on a compact disk. -/
theorem signedSlab_of_spatial_metric
    (hs : SteadySolitonEquations g f) (Φ : ℕ → PartialDiffeomorph JP I₄ (S × ℝ) M ∞)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hc₀ : Tendsto c atTop (𝓝 0))
    (a : E₃ → S) (ha : IsLocalDiffeomorph I₃ I₃ ∞ a) (q : S) (hq : a 0 = q)
    (β : ℝ → ℝ) (hβ : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ β) (hfix : EqOn β id (Icc (-3 : ℝ) 3))
    (hdom : ∀ n (z : V), (a z.1, β z.2) ∈ (Φ n).source)
    (r : ℝ) (hr : 0 < r) (k : ℝ) (hk : 0 < k)
    (hg : ∀ i j, MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-3 : ℝ) 3)
      (fun n => chartGramOnE (spatialChartMetric g (c n) (hc n) (fun z : V => Φ n (a z.1, β z.2))
        (markedCompressedChart_local a ha β hβ (Φ n) (hdom n))) 0 i j)
      (chartGramOnE (roundPatchMetric k hk a ha) 0 i j)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ t, (t = 1 ∨ t = -1) ∧
      SignedSlabConvergence (markedSlabHeight f Φ q c ∘ σ) a (closedBall 0 r) t := by
  let K := (closedBall (0 : E₃) (r+1)) ×ˢ Icc (-2 : ℝ) 2
  have him : closedBall (0 : E₃) r ×ˢ Icc (-1 : ℝ) 1 ⊆ interior K := by
    intro z hz
    rw [interior_prod_eq]
    refine ⟨?_, ?_⟩
    · exact interior_maximal ball_subset_closedBall isOpen_ball
        (closedBall_subset_ball (lt_add_one r) hz.1)
    · rw [interior_Icc]
      constructor <;> linarith [hz.2.1, hz.2.2]
  obtain ⟨σ, hσ, t, ht, hlim, hsmooth⟩ := exists_smooth_signed_patch_of_spatial_metric
    hs Φ c hc hc₀ a ha q hq β hβ hfix hdom r hr k hk hg
  exact ⟨σ, hσ, t, ht, signedSlab_of_smooth_chart a (closedBall 0 r) (isCompact_closedBall _ _)
    isOpen_interior him hlim hsmooth⟩

end BryantBlueprint.SphericalEnd

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.TorusCap

/-! # A continuous cap on the compact model

Pass the parameter bound to the dense extension one pair of times
at a time. The same bound then supplies joint continuity after folding
the interval onto the circle.
-/

open Set Filter Function Topology AddCircle

namespace Real

variable {X Y : Type*} [TopologicalSpace Y] {R L C K : ℝ}

/-- The extension inherits every pairwise parameter estimate even if
the continuous extensions were initially chosen separately. -/
theorem slope_of_dense {ι : X → Y} (dense : DenseRange ι)
    {f : Y → ℝ → ℝ} (cf : ∀ r, Continuous (fun y => f y r))
    (lip : ∀ x r s, |f (ι x) r - f (ι x) s| ≤ L * |r - s|) :
    ∀ y r s, |f y r - f y s| ≤ L * |r - s| := by
  intro y r s
  exact dense.induction_on (p := fun a => |f a r - f a s| ≤ L * |r - s|) y
    (isClosed_le ((cf r).sub (cf s)).abs continuous_const) (fun x => lip x r s)

/-- A uniform modulus in the second variable gives joint continuity
from continuity of the first-variable slices alone. -/
theorem continuous_of_slice_slope {Z : Type*} [PseudoMetricSpace Z]
    {f : Y → Z → ℝ} (cf : ∀ z, Continuous (fun y => f y z))
    (lip : ∀ y z w, |f y w - f y z| ≤ L * dist z w) : Continuous (uncurry f) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x, z⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have c : Continuous (fun p : Y × Z => f p.1 z) := (cf z).comp continuous_fst
  have lim : Tendsto (fun p : Y × Z => L * dist z p.2 + dist (f p.1 z) (f x z))
      (𝓝 (x, z)) (𝓝 0) := by
    have h : Continuous (fun p : Y × Z => L * dist z p.2 + dist (f p.1 z) (f x z)) :=
      (continuous_const.mul (continuous_const.dist continuous_snd)).add
        (c.dist continuous_const)
    simpa using h.tendsto (x, z)
  apply squeeze_zero (fun _ => dist_nonneg) _ lim
  rintro ⟨y, w⟩
  refine (dist_triangle _ (f y z) _).trans (add_le_add_left ?_ _)
  rw [Real.dist_eq]
  exact lip y z w

/-- Form the cap after extension, preserving the constant collar.
The supplied V is already defined on the regular torus product. -/
theorem exists_compact_cap {ι : X → Y} (dense : DenseRange ι)
    {v : X → ℝ → ℝ} {f : Y → ℝ → ℝ} (cf : ∀ r, Continuous (fun y => f y r))
    (ext : ∀ x r, f (ι x) r = v x r) (hr : 0 < R) (hl : 0 ≤ L) (hc : 0 < C)
    (lip : ∀ x r s, |v x r - v x s| ≤ L * |r - s|)
    {t : ℝ} (ht : t < R) (collar : ∀ x r, t ≤ |r| → |r| ≤ R → stripCap v C K x r = -K)
    {V : X → AddCircle (2 * R) × AddCircle (2 * R) → ℝ}
    (same : ∀ x r, |r| ≤ R → ∀ q, V x (squareQuotient (2 * R) (r, q)) = stripCap v C K x r) :
    ∃ g : Y × AddCircle (2 * R) × AddCircle (2 * R) → ℝ, Continuous g ∧
      (∀ x z, g (ι x, z) = V x z) ∧
      ∀ y r, t ≤ |r| → |r| ≤ R → ∀ q, g (y, squareQuotient (2 * R) (r, q)) = -K := by
  let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
  have bound := slope_of_dense (L := L) dense cf (fun x r s => by
    rw [ext, ext]
    exact lip x r s)
  have cc (r : ℝ) : Continuous (fun y => stripCap f C K y r) :=
    ((cf r).sub continuous_const).max continuous_const
  have seam (y : Y) (r : ℝ) (lo : t ≤ |r|) (hi : |r| ≤ R) : stripCap f C K y r = -K := by
    apply dense.induction_on (p := fun a => stripCap f C K a r = -K) y
      (isClosed_eq (cc r) continuous_const)
    intro x
    simpa only [stripCap, ext] using collar x r lo hi
  have ends (y : Y) : stripCap f C K y (-R) = stripCap f C K y R := by
    rw [seam y (-R) (by simpa [abs_of_pos hr] using ht.le) (by simp [abs_of_pos hr]),
      seam y R (by simpa [abs_of_pos hr] using ht.le) (by simp [abs_of_pos hr])]
  obtain ⟨W, rep, slope, _⟩ := exists_circle_stripCap hr hl hc.le
    (fun y r s _ _ => bound y r s) ends
  have slices (z : AddCircle (2 * R)) : Continuous (fun y => W y z) := by
    let r := (equivIco (2 * R) (-R) z).val
    have cr : (r : AddCircle (2 * R)) = z := coe_equivIco
    have mem : r ∈ Ico (-R) (-R + 2 * R) := (equivIco (2 * R) (-R) z).property
    have h : |r| ≤ R := abs_le.mpr ⟨mem.1, by linarith [mem.2]⟩
    have eq : (fun y => W y z) = fun y => stripCap f C K y r := funext fun y => cr ▸ rep y r h
    rw [eq]
    exact cc r
  refine ⟨fun p => W p.1 p.2.1, (continuous_of_slice_slope slices slope).comp
    (continuous_fst.prodMk continuous_snd.fst), ?_, ?_⟩
  · intro x z
    let r := (equivIco (2 * R) (-R) z.1).val
    let q := (equivIco (2 * R) (-R) z.2).val
    have mem : r ∈ Ico (-R) (-R + 2 * R) := (equivIco (2 * R) (-R) z.1).property
    have h : |r| ≤ R := abs_le.mpr ⟨mem.1, by linarith [mem.2]⟩
    have cz : squareQuotient (2 * R) (r, q) = z := Prod.ext coe_equivIco coe_equivIco
    rw [← cz, same x r h q]
    change W (ι x) (r : AddCircle (2 * R)) = stripCap v C K x r
    simpa only [stripCap, ext] using rep (ι x) r h
  · exact fun y r lo hi _ => (rep y r hi).trans (seam y r lo hi)

end Real

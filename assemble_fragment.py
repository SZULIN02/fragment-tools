"""Assemble a self-contained, import-free Lean fragment from toolkit modules.

Given (module file, [(decl_name, start_line, end_line), ...]) this script emits a
single .lean file that depends only on Mathlib, so the extracted lemmas can be
pasted into a single-file deliverable without import restrictions.
"""
import io

BASE = r"C:\Users\19260\goldbach-work\work\toolkit"
OUT = r"C:\Users\19260\goldbach-work\work\weil_fragment.lean"


def load(name):
    return io.open(f"{BASE}\\{name}.lean", encoding="utf-8").read().splitlines()


kloos = load("KloostermanDispersionKit")
weil = load("WeilDispersionKit")
ana = load("AnalyticTricksKit")
weyl = load("WeylDifferencingHuaKit")

HEADER = """import Mathlib

/-!
Adapted from goldbach-grh-circle-toolkit (Apache-2.0), author Crescent12138.
Reproduced here: the dependency closure of

  * `kloostermanSum_norm_le_prime`  (Kloosterman 1926 elementary fourth-moment
    bound `‖S(m,n;p)‖ ≤ 2^(1/4) p^(3/4)` on prime moduli), and
  * `twisted_incomplete_inv_sum_bound_prime` (the incomplete modular-inverse
    sum bound `≤ 2^(1/4) (2L/p^(1/4) + p^(3/4)(1+log p))`),

together with a local definition of the unit-frequency character `phase` and the
three small auxiliary lemmas the extracted proofs mention.
-/

open Finset Real AddCircle
open scoped ComplexConjugate BigOperators Classical

namespace ExtractedFragment

noncomputable def phase (x : Real) : Complex :=
  Complex.exp ((x : Complex) * (2 * (Real.pi : Complex) * Complex.I))

theorem norm_phase (x : Real) : ‖phase x‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp

theorem phase_add (x y : Real) : phase (x + y) = phase x * phase y := by
  unfold phase
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

theorem phase_neg (x : Real) : phase (-x) = (starRingEnd Complex) (phase x) := by
  unfold phase
  rw [show ((-x : Real) : Complex) = -((x : Real) : Complex) by push_cast; ring]
  rw [neg_mul]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem stdAddChar_intCast_eq_phase {q : Nat} [NeZero q] (j : Int) :
    ZMod.stdAddChar (j : ZMod q) = phase ((j : Real) / (q : Real)) := by
  rw [ZMod.stdAddChar_coe]
  unfold phase
  congr 1
  push_cast
  ring

theorem star_stdAddChar {q : Nat} [NeZero q] (a : ZMod q) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have h1 : ZMod.stdAddChar a = phase (((a.val : Int) : Real) / (q : Real)) := by
    rw [← stdAddChar_intCast_eq_phase, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h2 : ZMod.stdAddChar (-a) = phase (((-(a.val : Int) : Int) : Real) / (q : Real)) := by
    rw [← stdAddChar_intCast_eq_phase, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [h1, h2, RCLike.star_def]
  rw [show ((-(a.val : Int) : Int) : Real) / (q : Real)
        = -(((a.val : Int) : Real) / (q : Real)) by push_cast; ring]
  exact (phase_neg _).symm

/-! ## Auxiliary lemmas (AnalyticTricksKit / WeylDifferencingHuaKit) -/

"""

# small patches from other toolkit modules
PATCHES = [
    ("addCircle_lift_half", ana, 181, 192),
    ("fourier_one_sub_norm_ge", ana, 193, 211),
    ("harmonic_sum_le_one_add_log", weyl, 883, 905),
]

KLOOS = [
    ("norm_stdAddChar", 61, 65),
    ("sum_stdAddChar_mul", 79, 84),
    ("sum_stdAddChar_mul_left", 85, 92),
    ("kloostermanSum", 365, 368),
    ("kloostermanSum_comm", 369, 378),
    ("kloostermanSum_unit_scale", 397, 413),
    ("kloostermanSum_zero_zero", 414, 419),
    ("kloostermanSum_zero_right_prime", 420, 447),
    ("kloostermanSum_zero_left_prime", 448, 455),
    ("field_inv_sum_quad_card", 583, 746),
    ("kloostermanSum_fourth_sum_all_prime", 747, 828),
    ("kloostermanSum_fourth_sum_nonzero_prime", 829, 890),
    ("kloostermanSum_norm_pow_four_le_prime", 891, 951),
    ("kloostermanSum_norm_le_prime", 952, 967),
]

WEIL = [
    ("twistedInvSum", 367, 377),
    ("twisted_incomplete_inv_sum_eq_dft", 378, 446),
    ("phase_Ico_norm_le_inv_two_dist", 447, 498),
    ("addCircle_shifted_grid_norm_ge", 499, 544),
    ("freq_sub_of_linear", 545, 552),
    ("shifted_grid_term_eq", 553, 574),
    ("shifted_grid_geom_sum_le", 575, 775),
    ("twisted_incomplete_inv_sum_bound", 776, 815),
    ("twisted_incomplete_inv_sum_bound_prime", 816, 859),
]

pieces = [HEADER]
for name, src, s, e in PATCHES:
    pieces.append(f"/- source: {name} ({s}-{e}) -/\n")
    pieces.append("\n".join(src[s - 1:e]))
    pieces.append("\n\n")

pieces.append("/-! ## KloostermanDispersionKit closure -/\n\n")
for name, s, e in KLOOS:
    pieces.append(f"/- source: {name} (KloostermanDispersionKit.lean:{s}-{e}) -/\n")
    pieces.append("\n".join(kloos[s - 1:e]))
    pieces.append("\n\n")

pieces.append("/-! ## WeilDispersionKit closure -/\n\n")
for name, s, e in WEIL:
    pieces.append(f"/- source: {name} (WeilDispersionKit.lean:{s}-{e}) -/\n")
    pieces.append("\n".join(weil[s - 1:e]))
    pieces.append("\n\n")

# ---- additional Kloosterman/Dispersion pieces (Linnik-Friedlander-Iwaniec) ----
DISP = [
    ("addCircle_rat_norm_ge_min", 93, 121),
    ("stdAddChar_Ico_norm_le", 122, 189),
    ("stdAddChar_Ico_pos_norm_le", 190, 203),
    ("sum_q_div_two_min_le", 204, 270),
    ("incomplete_inv_sum_eq_kloosterman_dft", 1120, 1178),
    ("incomplete_kloosterman_inv_bound_prime", 1179, 1266),
    ("bilinearCongSum", 1267, 1274),
    ("bilinear_dispersion_cauchy_schwarz", 1275, 1310),
    ("interval_mod_fourier_variance_le", 1311, 1493),
    ("bilinear_dispersion_variance_prime", 1494, 1694),
    ("bilinear_congruence_dispersion_prime", 1695, 1719),
    ("bilinear_dispersion_beyond_sqrt_margin", 1720, 1800),
]
pieces.append("/-! ## Bilinear dispersion pieces (same file) -/\n\n")
for name, s, e in DISP:
    pieces.append(f"/- source: {name} (KloostermanDispersionKit.lean:{s}-{e}) -/\n")
    pieces.append("\n".join(kloos[s - 1:e]))
    pieces.append("\n\n")

pieces.append("\nend ExtractedFragment\n")

text = "".join(pieces)

# The `phase` definition now puts the argument on the left, so the intermediate
# `h1` in `shifted_grid_term_eq` is already the final shape: `exp_int_mul_two_pi_mul_I`
# applies directly.
OLD = """  have hint : phase (-((m : ℝ) * (j : ℝ))) = 1 := by
    unfold phase
    have h1 : ((2 * Real.pi * (-((m : ℝ) * (j : ℝ))) : ℝ) : ℂ) * Complex.I =
        ((-(m * (j : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1]
    exact Complex.exp_int_mul_two_pi_mul_I (-(m * (j : ℤ)))"""
NEW = """  have hint : phase (-((m : ℝ) * (j : ℝ))) = 1 := by
    unfold phase
    have h := Complex.exp_int_mul_two_pi_mul_I (-(m * (j : ℤ)))
    convert h using 2
    push_cast
    ring"""
if OLD in text:
    text = text.replace(OLD, NEW)
    print("patched shifted_grid_term_eq")
else:
    print("WARNING: shifted_grid_term_eq patch did not match")

io.open(OUT, "w", encoding="utf-8").write(text)
print("wrote", OUT, "lines:", text.count("\n") + 1)

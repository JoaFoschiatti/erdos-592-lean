import Std

/-!
# Tablas de bits en el núcleo

Una tabla de n filas se escribe mediante un número natural. Su bit n*j+i
es la cifra j de la fila i. Las operaciones de bits se aplican a todas
las filas con un solo cálculo. La interpretación de cada fila se usa
en las demostraciones, sin evaluarla en los certificados.
-/
namespace Particion592.Nucleo
variable {x y z n i k j u v : Nat}

private def construir (n i x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => construir n i x k ||| ((x.testBit (n*k+i)).toNat <<< k)

private theorem una (b : Bool) (i j : Nat) :
    (b.toNat <<< i).testBit j = (decide (i=j) && b) := by
  cases b
  · simp
  · simp [Nat.one_shiftLeft,Nat.testBit_two_pow]

private theorem construido (n i x k j : Nat) :
    (construir n i x k).testBit j = (decide (j<k) && x.testBit (n*j+i)) := by
  induction k with
  | zero => simp [construir]
  | succ k ih =>
    rw [construir,Nat.testBit_or,ih,una]
    by_cases e : k=j
    · subst j; simp
    by_cases t : j<k
    · simp [t,e,Nat.lt_succ_of_lt t]
    have g : ¬j<k+1 := by omega
    simp [t,e,g]

def fila (n i x : Nat) := construir n i x (x.log2+1)

theorem cifra (hi : i<n) (x j : Nat) :
    (fila n i x).testBit j = x.testBit (n*j+i) := by
  rw [fila,construido]
  by_cases h : j<x.log2+1
  · simp [h]
  have a : 1≤n := by omega
  have b : 1*j≤n*j := Nat.mul_le_mul_right j a
  have g : x.log2+1 ≤ n*j+i := by omega
  have q := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=x))
    (Nat.pow_le_pow_right (by decide : 0<2) g)
  simp [Nat.testBit_lt_two_pow q]

theorem ext (hi : i<n) (h : ∀ k, x.testBit (n*k+i) = y.testBit k) :
    fila n i x=y := Nat.eq_of_testBit_eq fun k => (cifra hi x k).trans (h k)

theorem distribucion (hi : i<n) :
    (n*j+i < n*k) ↔ j<k := by
  constructor
  · intro h
    exact Nat.lt_of_mul_lt_mul_left (by omega : n*j < n*k)
  intro h
  have a := Nat.mul_le_mul_left n h
  rw [Nat.mul_succ] at a
  omega

theorem leer_cero (hi : i<n) : fila n i 0 = 0 := by
  apply ext hi
  simp

theorem leer_y (hi : i<n) (x y : Nat) :
    fila n i (x &&& y) = (fila n i x &&& fila n i y) := by
  apply ext hi
  intro j
  simp only [Nat.testBit_and,cifra hi]

theorem leer_o (hi : i<n) (x y : Nat) :
    fila n i (x ||| y) = (fila n i x ||| fila n i y) := by
  apply ext hi
  intro j
  simp only [Nat.testBit_or,cifra hi]

theorem leer_xor (hi : i<n) (x y : Nat) :
    fila n i (x ^^^ y) = (fila n i x ^^^ fila n i y) := by
  apply ext hi
  intro j
  simp only [Nat.testBit_xor,cifra hi]

def bajar (n d x : Nat) := x >>> (n*d)
def subir (n d x : Nat) := x <<< (n*d)
def llenas (n w : Nat) := (1 <<< (n*w)) - 1
def corte (n w x : Nat) := x &&& llenas n w
def parte (n d w x : Nat) := corte n w (bajar n d x)
def zona (d w x : Nat) := (x >>> d) % (2^w)

theorem leer_bajar (hi : i<n) (d x : Nat) :
    fila n i (bajar n d x) = fila n i x >>> d := by
  apply ext hi
  intro j
  simp only [bajar,Nat.testBit_shiftRight,cifra hi,Nat.mul_add,Nat.add_assoc]

theorem leer_subir (hi : i<n) (d x : Nat) :
    fila n i (subir n d x) = fila n i x <<< d := by
  apply ext hi
  intro j
  rw [subir,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,cifra hi]
  have h : n*j+i≥n*d ↔ j≥d := by
    have := distribucion (j:=j) (k:=d) hi
    omega
  by_cases g : j≥d
  · have a := Nat.mul_le_mul_left n g
    have b : n*j+i-n*d=n*(j-d)+i := by rw [Nat.mul_sub];omega
    simp [h,g,b]
  simp [h,g]

theorem leer_llenas (hi : i<n) (w : Nat) :
    fila n i (llenas n w) = 2^w-1 := by
  apply ext hi
  intro j
  simp only [llenas,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,distribucion hi]

theorem leer_corte (hi : i<n) (w x : Nat) :
    fila n i (corte n w x) = fila n i x % 2^w := by
  rw [corte,leer_y hi,leer_llenas hi,Nat.and_two_pow_sub_one_eq_mod]

theorem leer_parte (hi : i<n) (d w x : Nat) :
    fila n i (parte n d w x) = zona d w (fila n i x) := by
  rw [parte,leer_corte hi,leer_bajar hi,zona]

theorem un_digito (hi : i<n) (x : Nat) : (fila n i x).testBit 0 = x.testBit i := by
  simpa using cifra hi x 0

theorem cota_corte (hi : i<n) (w x : Nat) : fila n i (corte n w x)<2^w := by
  rw [leer_corte hi]
  exact Nat.mod_lt _ (Nat.two_pow_pos w)

theorem mismo (n i : Nat) (e : x=y) : fila n i x=fila n i y := congrArg (fila n i) e

end Particion592.Nucleo

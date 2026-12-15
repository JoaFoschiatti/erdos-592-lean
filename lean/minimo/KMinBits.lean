import Std

/-!
# Comparación de enteros por planos de bits

En cada plano el bit i representa una cifra binaria del valor en i.
La lista empieza por las unidades. Se suma el posible coste a la columna
del destino y se compara contra la del origen. Todo se hace a la vez para
los estados seleccionados por la máscara.
-/
namespace Particion592.Reflejo.Minimo

def valor : List Nat → Nat → Nat
  | [],_ => 0
  | s::l,i => (s.testBit i).toNat + 2*valor l i

def quitar (a b : Nat) := a ^^^ (a &&& b)

def exceso (s d previo : Nat) := (s &&& previo) ||| quitar (s ||| previo) d

def malos (delta : Nat) : List Nat → Nat → Nat → Nat
  | [],deuda,llevo => quitar deuda llevo
  | s::l,deuda,llevo =>
    let d := s >>> delta
    malos delta l (exceso s (d ^^^ llevo) deuda) (d &&& llevo)

def pasa (l : List Nat) (filtro delta tasa : Nat) :=
  filtro &&& (malos delta l 0 (if tasa=1 then filtro else 0)) == 0

private theorem cuenta_binaria (a b : Nat) (s d p q : Bool) :
    let t := d ^^ q
    let f := (s && p) || ((s || p) ^^ ((s || p) && t))
    (s.toNat+2*a+p.toNat ≤ d.toNat+2*b+q.toNat) ↔
      (a+f.toNat ≤ b+(d && q).toNat) := by
  cases s <;> cases d <;> cases p <;> cases q <;> simp [Bool.toNat] <;> omega

theorem comparar (l : List Nat) (delta i deuda llevo : Nat) :
    (malos delta l deuda llevo).testBit i = false ↔
    valor l i + (deuda.testBit i).toNat ≤
      valor l (delta+i) + (llevo.testBit i).toNat := by
  induction l generalizing deuda llevo with
  | nil =>
    simp only [valor,malos,quitar,Nat.testBit_xor,Nat.testBit_and]
    cases deuda.testBit i <;> cases llevo.testBit i <;> decide
  | cons s l ih =>
    rw [malos,ih,valor,valor]
    simp only [exceso,quitar,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
      Nat.testBit_shiftRight]
    exact (cuenta_binaria _ _ _ _ _ _).symm

theorem desigualdad {l : List Nat} {delta i filtro tasa : Nat}
    (e : pasa l filtro delta tasa) (h : filtro.testBit i) :
    valor l i ≤ valor l (delta+i) + tasa := by
  have a := congrArg (fun x : Nat => x.testBit i) (eq_of_beq (show
    filtro &&& (malos delta l 0 (if tasa=1 then filtro else 0)) == 0 from e))
  rw [Nat.testBit_and,h,Bool.true_and,Nat.zero_testBit,comparar] at a
  by_cases q : tasa=1
  · simpa [q,h] using a
  · exact Nat.le_trans (by simpa [q] using a : valor l i ≤ valor l (delta+i))
      (Nat.le_add_right _ _)

end Particion592.Reflejo.Minimo
#print axioms Particion592.Reflejo.Minimo.desigualdad

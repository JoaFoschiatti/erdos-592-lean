import EmpaqueK

/-!
# Un diccionario de lenguajes regulares

La etiqueta de estado termina en un bit de polaridad. En la palabra
vacía ese bit da la respuesta. Para el resto se busca una terna de
destinos, uno por letra. Cambiar la polaridad complementa el lenguaje.

El espacio de estados se reparte en bancos. Para la corrección no hace
falta comprobar cómo se obtuvieron las tablas de transición.
-/
namespace Particion592.Nucleo

structure Mundo where
  m : Nat
  w : Nat
  banco : Nat → Nat

def Mundo.n (A : Mundo) := tam A.m

variable {A : Mundo} {q x k i j m : Nat}

def Mundo.bruto (A : Mundo) (q : Nat) :=
  fila A.n (q%2^A.m) (A.banco (q >>> A.m)) % 2^(3*A.w)

def Mundo.salto (A : Mundo) (q x : Nat) :=
  zona (A.w*(x-1)) A.w (A.bruto (q >>> 1)) ^^^ (q &&& 1)

def Mundo.acepta (A : Mundo) : Nat → List Nat → Bool
  | q,[] => q.testBit 0
  | q,x::l => A.acepta (A.salto q x) l

def negado (q : Nat) := q ^^^ 1

theorem negado_negado (q : Nat) : negado (negado q)=q := by
  rw [negado,negado,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem invertir_signo (q : Nat) : (negado q).testBit 0= !(q.testBit 0) := by
  rw [negado,Nat.testBit_xor]
  cases q.testBit 0 <;> rfl

theorem sin_signo (q : Nat) : negado q >>> 1=q >>> 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have a : (1:Nat).testBit (1+j) = false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : 1<2^1) (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [negado,Nat.testBit_shiftRight,a]

theorem tiene_signo (q : Nat) : negado q &&& 1 = negado (q &&& 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [negado,Nat.testBit_and,Nat.testBit_xor]
  cases q.testBit j <;> cases (1:Nat).testBit j <;> rfl

theorem salto_negado (A : Mundo) (q x : Nat) :
    A.salto (negado q) x=negado (A.salto q x) := by
  rw [Mundo.salto,Mundo.salto,sin_signo,tiene_signo]
  simp only [negado,Nat.xor_assoc]

theorem complementario (A : Mundo) (q : Nat) (s : List Nat) :
    A.acepta (negado q) s= !(A.acepta q s) := by
  induction s generalizing q with
  | nil => exact invertir_signo q
  | cons x s ih => rw [Mundo.acepta,Mundo.acepta,salto_negado,ih]

/-- El banco 0 se usa en las filas que indica la máscara, y el banco b
en todas las demás. Cada etiqueta de fila incluye la dirección leída. -/
def Mundo.directorio (A : Mundo) (b mascara : Nat) :=
  let L := 3*A.w
  let datos := opcion (repetir A.n mascara 7) (A.banco 0) (A.banco b)
  let alto := corte A.n A.w (opcion (repetir A.n mascara 7) 0 (constante A.n A.w b))
  let id := indices A.m ||| subir A.n A.m alto
  empaquetar A.n L datos id

theorem direccion_directorio {b mascara : Nat} (ancho : 3*A.w≤128) (hb : b<2^A.w)
    (hi : i<A.n) :
    let z := fila A.n i (A.directorio b mascara)
    A.bruto (z >>> (3*A.w)) = z % 2^(3*A.w) := by
  let n := A.n
  let L := 3*A.w
  let datos := opcion (repetir n mascara 7) (A.banco 0) (A.banco b)
  let alto := corte n A.w (opcion (repetir n mascara 7) 0 (constante n A.w b))
  let t := if mascara.testBit i then 0 else b
  have h : L≤2^7 := ancho
  have h1 : A.w≤2^7 := by omega
  have dato : fila n i datos % 2^L = fila n i (A.banco t) % 2^L := by
    rw [← leer_corte hi,elegir_tramo hi h]
    unfold t
    split <;> rfl
  have ha : fila n i alto=t := by
    unfold alto
    rw [elegir_tramo hi h1,leer_constante hi,leer_cero hi,
      Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hb,Nat.zero_mod]
  let idx := indices A.m ||| subir n A.m alto
  have ind : fila n i idx = direccion A.m i t := by
    unfold idx
    have ze : fila A.n i (indices A.m) = i := leer_indices hi
    rw [leer_o hi,leer_subir hi,ha,ze]
    rfl
  change A.bruto (fila n i (empaquetar n L datos idx) >>> L) =
    fila n i (empaquetar n L datos idx) % 2^L
  rw [leer_empaque hi,arriba,abajo,ind,dato,Mundo.bruto,baja_dir hi,alta_dir hi]

def buscar (A : Mundo) (b mascara q d : Nat) (r : Red) :=
  3*A.w ≤ 128 && b < 1 <<< A.w &&
    contiene A.n (4*A.w) (A.directorio b mascara)
      (empaquetar A.n (3*A.w) d (bajar A.n 1 q)) r

def Asociado (A : Mundo) (q d : Nat) :=
  ∀ i<A.n, A.bruto (fila A.n i q >>> 1) = fila A.n i d % 2^(3*A.w)

theorem buscado {b mascara q d : Nat} {r : Red} (e : buscar A b mascara q d r) :
    Asociado A q d := by
  obtain ⟨p,v⟩ := Bool.and_eq_true_iff.mp e
  simp only [Bool.and_eq_true,Nat.one_shiftLeft,decide_eq_true_eq] at p
  intro i hi
  obtain ⟨j,hj,k⟩ := contiene_bien v i hi
  have h := direccion_directorio (b:=b) (mascara:=mascara) p.1 p.2 hj
  dsimp only at h
  rw [← k,leer_empaque hi,arriba,abajo,leer_bajar hi] at h
  exact h

def destino (A : Mundo) (q d x : Nat) :=
  parte A.n (A.w*(x-1)) A.w (corte A.n (3*A.w) d) ^^^ corte A.n 1 q

theorem leer_destino {q d : Nat} (a : Asociado A q d) (hi : i<A.n) (x : Nat) :
    fila A.n i (destino A q d x) = A.salto (fila A.n i q) x := by
  rw [destino,leer_xor hi,leer_parte hi,leer_corte hi,leer_corte hi,
    Mundo.salto,a i hi,inferior_uno]

end Particion592.Nucleo
#print axioms Particion592.Nucleo.buscado

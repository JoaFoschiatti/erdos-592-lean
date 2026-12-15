import DiccionarioK

/-!
# Disyunciones de tres lenguajes

Una terna asegura que en toda palabra válida se satisface al menos uno de
sus tres predicados. Se verifica la condición en vacío y, para cada letra,
que la terna de destinos vuelve a figurar en la tabla.
-/
namespace Particion592.Nucleo

def ternaria (s : List Nat) := ∀ x ∈ s, 1≤x ∧ x≤3

def Vale (A : Mundo) (a b c : Nat) (s : List Nat) :=
  A.acepta a s = true ∨ A.acepta b s = true ∨ A.acepta c s = true

def Union (A : Mundo) (a b c : Nat) :=
  ∀ s : List Nat, ternaria s → Vale A a b c s

structure Terna where
  a : Nat
  b : Nat
  c : Nat

def Terna.unir (t : Terna) (n w : Nat) :=
  empaquetar n w t.a (empaquetar n w t.b t.c)

def Terna.bien (t : Terna) (n w : Nat) :=
  0<w && corte n w t.a == t.a && corte n w t.b == t.b &&
    corte n 1 (t.a ||| t.b ||| t.c) == llenas n 1

def Terna.sig (A : Mundo) (t d : Terna) (x : Nat) : Terna :=
  ⟨destino A t.a d.a x,destino A t.b d.b x,destino A t.c d.c x⟩

variable {A : Mundo} {q x k i j m n w z : Nat} {t d : Terna}

theorem ancho_columna (hi : i<n) (h : corte n w z=z) : fila n i z<2^w := by
  have a := cota_corte hi w z
  rwa [h] at a

theorem ancho_salto (h : 0<A.w) (q x : Nat) : A.salto q x < 2^A.w := by
  unfold Mundo.salto zona
  apply Nat.xor_lt_two_pow
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [inferior_uno]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0<2))
    (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤A.w from h))

theorem extraer_pareja {a b c d : Nat} (ha : a<2^w) (hc : c<2^w)
    (e : pareja w a b=pareja w c d) : a=c ∧ b=d := by
  have p := congrArg (fun t => t%2^w) e
  have q := congrArg (fun t => t >>> w) e
  rw [abajo,abajo,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at p
  rw [arriba,arriba] at q
  exact ⟨p,q⟩

theorem vacia (hi : i<n) (h : t.bien n w) :
    Vale A (fila n i t.a) (fila n i t.b) (fila n i t.c) [] := by
  have u := eq_of_beq (Bool.and_eq_true_iff.mp h).2
  have r := congrArg (fun x : Nat => x.testBit i) u
  change (corte n 1 (t.a ||| t.b ||| t.c)).testBit i = (llenas n 1).testBit i at r
  simp only [corte,llenas,Nat.mul_one,Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_two_pow_sub_one,hi,decide_true,Bool.and_true,Bool.or_eq_true] at r
  simpa only [Vale,Mundo.acepta,un_digito hi,or_assoc] using r

def Continua (A : Mundo) (t : Terna) (x : Nat) :=
  ∀ i<A.n, ∃ j<A.n,
    A.salto (fila A.n i t.a) x = fila A.n j t.a ∧
    A.salto (fila A.n i t.b) x = fila A.n j t.b ∧
    A.salto (fila A.n i t.c) x = fila A.n j t.c

theorem sucesores (h : t.bien A.n A.w)
    (a : Asociado A t.a d.a) (b : Asociado A t.b d.b) (c : Asociado A t.c d.c)
    (u : Contiene A.n (t.unir A.n A.w) ((Terna.sig A t d x).unir A.n A.w)) :
    Continua A t x := by
  intro i hi
  obtain ⟨j,hj,v⟩ := u _ hi
  simp only [Terna.unir,Terna.sig,leer_empaque hi,leer_empaque hj,
    leer_destino a hi,leer_destino b hi,leer_destino c hi] at v
  simp only [Terna.bien,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hw,ea⟩,eb⟩,_⟩ := h
  obtain ⟨qa,t⟩ := extraer_pareja (ancho_salto hw _ _) (ancho_columna hj ea) v
  exact ⟨j,hj,qa,extraer_pareja (ancho_salto hw _ _) (ancho_columna hj eb) t⟩

def Correctas (A : Mundo) (t : Terna) :=
  ∀ i<A.n, Union A (fila A.n i t.a) (fila A.n i t.b) (fila A.n i t.c)

theorem validar (h : t.bien A.n A.w)
    (uno : Continua A t 1) (dos : Continua A t 2) (tres : Continua A t 3) :
    Correctas A t := by
  intro i hi s ok
  induction s generalizing i with
  | nil => exact vacia hi h
  | cons x l ih =>
    have z := ok x List.mem_cons_self
    have k : Continua A t x := by
      rcases show x=1 ∨ x=2 ∨ x=3 by omega with rfl|rfl|rfl <;> assumption
    obtain ⟨j,hj,p,q,r⟩ := k i hi
    simp only [Vale,Mundo.acepta,p,q,r]
    exact ih j hj fun y e => ok _ (List.mem_cons_of_mem _ e)

end Particion592.Nucleo
#print axioms Particion592.Nucleo.validar

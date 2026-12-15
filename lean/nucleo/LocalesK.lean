import SacarK
import ResolucionK

/-!
# Encadenar las ternas para obtener cláusulas locales

Cada segmento de la palabra lleva un estado de entrada del diccionario.
El estado de una variable usa 26 bits y el resto de su campo indica qué
segmento mira. El resumen de la prueba a partir de una fila es una
disyunción. Si fallan las alternativas del tramo ya leído, se deduce el
estado que pasa a la fila siguiente.
-/
namespace Particion592.Nucleo
abbrev Textos := Nat → List Nat

structure Cabecera where
  cantidad : Nat
  bases : Nat
  nombres : Nat

def Cabecera.col (R : Cabecera) (i : Nat) := campo R.nombres i >>> 26
def Cabecera.act (R : Cabecera) (i : Nat) := campo R.nombres i &&& ((1 <<< 26)-1)
def Cabecera.codigo (R : Cabecera) (l : Nat) :=
  R.act (l >>> 1) ^^^ (l &&& 1)

def Admite (A : Mundo) (R : Cabecera) (U : Textos) :=
  ∀ j<R.cantidad, ternaria (U j) ∧ A.acepta (campo R.bases j) (U j)

def valores (A : Mundo) (R : Cabecera) (U : Textos) : Verdad :=
  fun i => A.acepta (R.act i) (U (R.col i))

def Marco (A : Mundo) (R : Cabecera) (P : Textos → Prop) : Hipotesis :=
  fun v => ∃ U, Admite A R U ∧ P U ∧ v=valores A R U

variable {A : Mundo} {R : Cabecera} {j n i : Nat} {U : Textos} {p : Terna}
    {L : List Nat} {P : Textos → Prop}

theorem marca {l : Nat} (h : R.col (l >>> 1) = j) :
    afirma (valores A R U) l = A.acepta (R.codigo l) (U j) := by
  unfold afirma valores Cabecera.codigo
  rw [h,inferior_uno,Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one l with e|e
  · simp [e]
  rw [e,← negado,complementario]
  simp

def pertenece (R : Cabecera) (j u l : Nat) :=
  R.col (l >>> 1)==j && R.codigo l==u

def encadenar (R : Cabecera) (n : Nat) (p : Terna) (j : Nat) :
    Nat → Nat → List Nat → Bool
  | _,_,[] => false
  | _,_,[_] => false
  | i,q,x::y::l =>
    i<n && campo p.a i==q && pertenece R j (campo p.b i) x &&
    if l.isEmpty then pertenece R j (campo p.c i) y
    else encadenar R n p j (i+1) (negado (campo p.c i)) (y::l)
termination_by structural _ _ l => l

theorem presente {x u : Nat} (h : pertenece R j u x) :
    afirma (valores A R U) x=A.acepta u (U j) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  rw [marca (eq_of_beq a),eq_of_beq b]

theorem encadenada (s : Serie A n p) (ok : ternaria (U j))
    {q : Nat} (e : encadenar R n p j i q L)
    (f : A.acepta q (U j)=false) :
    ∃ l∈L, afirma (valores A R U) l := by
  induction L generalizing i q with
  | nil => contradiction
  | cons x l ih =>
    cases l with
    | nil => contradiction
    | cons y l =>
      rw [encadenar] at e
      obtain ⟨c,t⟩ := Bool.and_eq_true_iff.mp e
      obtain ⟨c,b⟩ := Bool.and_eq_true_iff.mp c
      obtain ⟨g,a⟩ := Bool.and_eq_true_iff.mp c
      have k := s i (of_decide_eq_true g) _ ok
      unfold Vale at k
      rw [eq_of_beq a,f] at k
      rcases k with u|v|w
      · contradiction
      · exact ⟨x,List.mem_cons_self,(presente b).trans v⟩
      cases l with
      | nil => exact ⟨y,by simp,(presente (show pertenece R j (campo p.c i) y from t)).trans w⟩
      | cons z l =>
        have h : encadenar R n p j (i+1) (negado (campo p.c i)) (y::z::l) := t
        obtain ⟨u,m,g⟩ := ih h (by rw [complementario,w];rfl)
        exact ⟨u,List.mem_cons_of_mem x m,g⟩

structure ReglaLocal where
  fila : Nat
  lugar : Nat
  texto : List Nat

def comprobarLocal (R : Cabecera) (n : Nat) (p : Terna) (z : ReglaLocal) :=
  z.lugar<R.cantidad &&
    encadenar R n p z.lugar z.fila (negado (campo R.bases z.lugar)) z.texto

def bancoLocal (s : Coleccion ReglaLocal) : Banco := s.map fun x => mascara x.texto

theorem locales {s : Coleccion ReglaLocal} (g : Serie A n p)
    (h : s.todas (comprobarLocal R n p)) : Acredita (Marco A R P) (bancoLocal s) := by
  intro i v hv
  obtain ⟨U,a,_,rfl⟩ := hv
  have z := Coleccion.de_todas h i
  obtain ⟨lim,e⟩ := Bool.and_eq_true_iff.mp z
  obtain ⟨u,fin⟩ := a _ (of_decide_eq_true lim)
  obtain ⟨l,m,b⟩ := encadenada g u e (by rw [complementario,fin];rfl)
  rw [bancoLocal,Coleccion.en_map]
  exact ⟨l,en_mascara m,b⟩

end Particion592.Nucleo
#print axioms Particion592.Nucleo.locales

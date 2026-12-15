import CoserK

/-!
# Cobertura de un dominio por la descomposición en segmentos

Los identificadores del banco de la cabecera y los del banco global
pueden diferir. Cada paso de la descomposición comprueba las dos tablas.
-/
namespace Particion592.Nucleo
open Verificador (Partes junta junta_cons)

def etiqueta : List Molde → Nat
  | [] => 0
  | f::_ => campo f.b 0

def idiomas (s : List Molde) := s.map fun f => campo f.a 0

def unirColumnas (V W : Ventana) (T : Lote) : List Molde → Bool
  | [] => false
  | [f] => pega V W T none f
  | f::g::s => pega V W T (some (campo g.b 0)) f && unirColumnas V W T (g::s)

def probarDominio (V W : Ventana) (T : Lote) (R : Cabecera) (s : List Molde) (q : Nat) :=
  unirColumnas V W T s && etiqueta s==q &&
    idiomas s==(List.range R.cantidad).map (campo R.bases)

variable {A B : Mundo} {R : Cabecera} {T : Lote} {V W : Ventana} {s : List Molde}
    {w : List Nat} {q : Nat} {t : Partes} {l : List Nat}

theorem partes (d : Fidedigna V B) (g : Fidedigna W A) (p : Lote.vale A T)
    (e : unirColumnas V W T s) (v : ternaria w) (h : A.acepta (etiqueta s) w) :
    ∃ t : Partes, Autorizadas B (idiomas s) t ∧ w=junta t := by
  induction s generalizing w with
  | nil => contradiction
  | cons f s ih =>
    cases s with
    | nil =>
      have y : pega V W T none f := e
      have k := of_decide_eq_true (Bool.and_eq_true_iff.mp y).1
      obtain ⟨l,t,rfl,a,b,c⟩ := corte_molde d g p y k w v h
      change t=[] at c
      subst t
      exact ⟨[l],⟨b,a,trivial⟩,List.append_nil _⟩
    | cons u s =>
      rw [unirColumnas] at e
      obtain ⟨y,z⟩ := Bool.and_eq_true_iff.mp e
      have k := of_decide_eq_true (Bool.and_eq_true_iff.mp y).1
      obtain ⟨l,t,rfl,a,b,c⟩ := corte_molde d g p y k w v h
      obtain ⟨r,rfl,h1,v1⟩ := c
      obtain ⟨m,am,rfl⟩ := ih z v1 h1
      have ne : m≠[] := by intro q;subst m;exact am
      exact ⟨l::m,⟨b,a,am⟩,(junta_cons ne).symm⟩

def textoDe (s : Partes) : Textos := fun i => s[i]?.getD []

theorem texto_valido {i : Nat} {r : Nat} (e : Autorizadas A l t)
    (v : l[i]?=some r) : ternaria (textoDe t i) ∧ A.acepta r (textoDe t i) := by
  induction l generalizing t i with
  | nil => simp at v
  | cons q l ih =>
    cases t with
    | nil => contradiction
    | cons w t =>
      cases i with
      | zero =>
        simp at v
        subst q
        exact ⟨e.1,e.2.1⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at v
        exact ih (t:=t) (i:=i) e.2.2 v

theorem toda_palabra (s : Partes) : (List.range s.length).map (textoDe s)=s := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp [textoDe,hj]

theorem dominio_bien (d : Fidedigna V B) (g : Fidedigna W A) (p : Lote.vale A T)
    (e : probarDominio V W T R s q) (a : Resuelto B R) : Logrado A q := by
  simp only [probarDominio,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨⟨b,rfl⟩,r⟩ := e
  intro w v h
  obtain ⟨t,m,rfl⟩ := partes d g p b v h
  rw [r] at m
  have k := m.longitud
  simp only [List.length_map,List.length_range] at k
  have u : Admite B R (textoDe t) := by
    intro j hj
    exact texto_valido m (by simp [hj])
  have f := a (textoDe t) u
  rwa [concatenar,k,toda_palabra] at f

end Particion592.Nucleo
#print axioms Particion592.Nucleo.dominio_bien

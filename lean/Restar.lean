import Alcance

/-!
# Eliminar sublenguajes ya cubiertos

La verificación final parte de todas las palabras impares ternarias.
Al final se permite el reflejo de los lenguajes ya demostrados. No hay
que confiar en que los dominios propuestos coincidan con sus nombres.
-/
namespace Particion592.Verificador

def CubreAF (D : Nat) (a : AF) := ∀ w, Valida w → acepta a w → Cubre D w

def quitar (D : Nat) : List Receta → AF → Bool
  | [],a => vacio a
  | p::t,a =>
    match (verificarDirecta D p).bind (resta a) with
    | none => false
    | some b => quitar D t b

variable {D : Nat} {a b : AF} {l : List Receta} {w : Palabra}

theorem quitar_correcto (h : quitar D l a) : CubreAF D a := by
  induction l generalizing a with
  | nil =>
    intro w _ u
    have e := vacio_no h w
    rw [u] at e
    contradiction
  | cons p t ih =>
    intro w v u
    rw [quitar] at h
    cases e : (verificarDirecta D p).bind (resta a) with
    | none => rw [e] at h;exact (Bool.false_ne_true h).elim
    | some b =>
      rw [e] at h
      obtain ⟨d,q,k⟩ := Option.bind_eq_some_iff.mp e
      cases z : acepta d w with
      | true => exact directa_bien q v z
      | false =>
        apply ih h w v
        rw [resta_bien k v,u,z]
        rfl

def impares : AF := #[⟨1,1,1,false⟩,⟨0,0,0,true⟩]

theorem es_impar (w : Palabra) :
    acepta impares w = decide (w.length%2=1) := by
  have e (j : Nat) (h : j<2) : (motor impares).corre j w=(j+w.length)%2 := by
    induction w generalizing j with
    | nil => exact (Nat.mod_eq_of_lt h).symm
    | cons k w ih =>
      rw [Motor.corre_cons,List.length_cons]
      have r : (motor impares).lee j k=(j+1)%2 := by
        rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> simp [motor,paso,fila,impares,Fila.paso]
      rw [r,ih _ (Nat.mod_lt _ (by decide))]
      omega
  unfold acepta Motor.dice
  change (fila impares ((motor impares).corre 0 w)).final=_
  rw [e 0 (by decide),Nat.zero_add]
  have h := Nat.mod_lt w.length (by decide : 0<2)
  rcases (show w.length%2=0 ∨ w.length%2=1 by omega) with z|z <;> rw [z] <;> rfl

def remanente : List AF → AF → Option AF
  | [],r => some r
  | d::t,r => (resta r d).bind (remanente t)

theorem remanente_conserva {t : List AF} (h : remanente t a=some b)
    (d : ∀ u ∈ t, CubreAF D u) (v : Valida w) (g : acepta a w) (no : ¬Cubre D w) :
    acepta b w := by
  induction t generalizing a with
  | nil => cases h;exact g
  | cons x l ih =>
    obtain ⟨z,u,k⟩ := Option.bind_eq_some_iff.mp h
    apply ih k (fun _ e => d _ (List.mem_cons_of_mem _ e)) _ 
    rw [resta_bien u v,g]
    have e : acepta x w=false := Bool.eq_false_iff.mpr fun t => no (d x List.mem_cons_self w v t)
    rw [e];rfl

def agotado (r : AF) :=
  match (inverso r).bind (comun r) with
  | none => false
  | some t => vacio t

def agotar (t : List AF) := ((remanente t impares).map agotado).getD false

/-- Versión computacional del enunciado de cobertura. -/
def Exhaustivo (D : Nat) := ∀ w, Valida w → w.length%2=1 → Cubre D w

theorem agotar_bien {t : List AF} (h : agotar t) (d : ∀ u ∈ t, CubreAF D u) :
    Exhaustivo D := by
  intro w v odd
  apply Classical.byContradiction
  intro no
  unfold agotar at h
  cases e : remanente t impares with
  | none => rw [e] at h;exact (Bool.false_ne_true h).elim
  | some r =>
    rw [e] at h
    change agotado r=true at h
    have q := remanente_conserva e d v (by rw [es_impar,decide_eq_true odd]) no
    have u := remanente_conserva e d v.girar
      (by rw [es_impar,List.length_reverse,decide_eq_true odd]) (fun a => no a.girar)
    rw [agotado] at h
    cases y : (inverso r).bind (comun r) with
    | none => rw [y] at h;exact (Bool.false_ne_true h).elim
    | some s =>
      rw [y] at h
      obtain ⟨_,m,f⟩ := Option.bind_eq_some_iff.mp y
      have z := vacio_no h w
      rw [comun_bien f v,q,(inverso_bien m v).mpr u] at z
      exact Bool.false_ne_true z.symm

end Particion592.Verificador
#print axioms Particion592.Verificador.agotar_bien

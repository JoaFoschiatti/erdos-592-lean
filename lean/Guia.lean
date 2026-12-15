import BloquesEvento

/-!
# Intercambio de historias completas por bloques

El registro de cada bloque conserva su propietario o su único evento,
y el estado de los turnos al terminarlo. Si tres ejecuciones tienen la
misma guía, se puede tomar de cada una la proyección a una pareja. La
historia que se obtiene preserva los turnos sin igualar las longitudes.
-/
namespace Particion592.Prefijos
open Reflejo
abbrev Clave := Clase × Estado
abbrev Partes := List Parte

def extremo (s : Estado) (p : Parte) := despues s p.datos

def guia : Estado → Partes → List Clave
  | _, [] => []
  | s, p::t => (p.clase,extremo s p) :: guia (extremo s p) t

def visible (i : Actor) (p : Parte) := p.datos.filter (mira i)
def proyeccion (i : Actor) (t : Partes) := t.map (visible i)

theorem longitud_guia (s : Estado) (t : Partes) : (guia s t).length=t.length := by
  induction t generalizing s with
  | nil => rfl
  | cons p t ih => rw [guia,List.length_cons,List.length_cons,ih]

variable {s : Estado} {p q : Historia} {a b c : Parte} {k i : Actor}

theorem lector : Lectura s (p++q) ↔ (Lectura s p ∧ Lectura (despues s p) q) := by
  induction p generalizing s with
  | nil => exact ⟨fun t => ⟨.vacia _,t⟩,fun t => t.2⟩
  | cons e p ih =>
    constructor
    · intro g
      cases g with
      | mas h t =>
        obtain ⟨u,v⟩ := ih.mp t
        exact ⟨.mas h u,v⟩
    rintro ⟨g,v⟩
    cases g with
    | mas h u => exact .mas h (ih.mpr ⟨u,v⟩)

theorem separa {t : Partes} : total s (concatenar (a::t)) ↔
    Lectura s a.datos ∧ total (extremo s a) (concatenar t) := by
  simp only [concat_cons,total,lector,despues,List.foldl_append,extremo,and_assoc]

theorem invisible (h : a.clase=Clase.libre k) (no : i≠k) : visible i a=[] := by
  have v := a.vale
  rw [h] at v
  apply List.filter_eq_nil_iff.mpr
  intro e he
  obtain ⟨u,p⟩ := v.2 e he
  exact fun t => no ((un_solo_eje u t).symm.trans p)

theorem fija_unica {e : Evento} (h : a.clase=Clase.fija e) (u : b.clase=Clase.fija e) :
    a.datos=b.datos := by
  have q := a.vale
  have f := b.vale
  rw [h] at q
  rw [u] at f
  exact q.2.trans f.2.symm

theorem bloque (aa : Lectura s a.datos) (bb : Lectura s b.datos) (cc : Lectura s c.datos)
    (e : a.clase=b.clase) (f : a.clase=c.clase)
    (i : extremo s a=extremo s b) (j : extremo s a=extremo s c) :
    ∃ r, Lectura s r.datos ∧ r.clase=a.clase ∧ extremo s r=extremo s a ∧
      visible 0 r=visible 0 a ∧ visible 1 r=visible 1 b ∧ visible 2 r=visible 2 c := by
  cases h : a.clase with
  | fija t =>
    refine ⟨a,aa,h,rfl,rfl,?_,?_⟩
    · unfold visible;rw [fija_unica h (e.symm.trans h)]
    · unfold visible;rw [fija_unica h (f.symm.trans h)]
  | libre k =>
    have l := e.symm.trans h
    have r := f.symm.trans h
    rcases tres k with rfl|rfl|rfl
    · exact ⟨a,aa,h,rfl,rfl,(invisible h (by decide : (1:Actor)≠0)).trans
        (invisible l (by decide)).symm,(invisible h (by decide : (2:Actor)≠0)).trans
        (invisible r (by decide)).symm⟩
    · exact ⟨b,bb,l,i.symm,(invisible l (by decide : (0:Actor)≠1)).trans
        (invisible h (by decide)).symm,rfl,(invisible l (by decide : (2:Actor)≠1)).trans
        (invisible r (by decide)).symm⟩
    · exact ⟨c,cc,r,j.symm,(invisible r (by decide : (0:Actor)≠2)).trans
        (invisible h (by decide)).symm,(invisible r (by decide : (1:Actor)≠2)).trans
        (invisible l (by decide)).symm,rfl⟩

theorem mezclar_historias {x y z : Partes}
    (a : total s (concatenar x)) (b : total s (concatenar y)) (c : total s (concatenar z))
    (u : guia s x=guia s y) (v : guia s x=guia s z) :
    ∃ r, total s (concatenar r) ∧ guia s r=guia s x ∧
      proyeccion 0 r=proyeccion 0 x ∧ proyeccion 1 r=proyeccion 1 y ∧
        proyeccion 2 r=proyeccion 2 z := by
  induction x generalizing s y z with
  | nil =>
    have m := congrArg List.length u
    have n := congrArg List.length v
    simp only [longitud_guia,List.length_nil] at m n
    obtain rfl := List.length_eq_zero_iff.mp m.symm
    obtain rfl := List.length_eq_zero_iff.mp n.symm
    exact ⟨[],a,rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    cases y with
    | nil => simp [guia] at u
    | cons y ys =>
      cases z with
      | nil => simp [guia] at v
      | cons z zs =>
        obtain ⟨e,i⟩ := separa.mp a
        obtain ⟨f,j⟩ := separa.mp b
        obtain ⟨g,k⟩ := separa.mp c
        simp only [guia,List.cons.injEq,Prod.mk.injEq] at u v
        obtain ⟨⟨l,ly⟩,uy⟩ := u
        obtain ⟨⟨r,rz⟩,vz⟩ := v
        obtain ⟨w,hw,eq,t,tx,ty,tz⟩ := bloque e f g l r ly rz
        rw [← ly] at j uy
        rw [← rz] at k vz
        obtain ⟨m,cm,mh,mx,my,mz⟩ := ih i j k uy vz
        refine ⟨w::m,separa.mpr ⟨hw,by rw [t];exact cm⟩,?_,?_,?_,?_⟩
        · simp only [guia,eq,t,mh]
        · exact List.cons.injEq _ _ _ _ |>.mpr ⟨tx,mx⟩
        · exact List.cons.injEq _ _ _ _ |>.mpr ⟨ty,my⟩
        · exact List.cons.injEq _ _ _ _ |>.mpr ⟨tz,mz⟩

end Particion592.Prefijos
#print axioms Particion592.Prefijos.mezclar_historias

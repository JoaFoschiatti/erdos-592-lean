import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg41extra : Nat := tomaNumero% "datos/P5-41.extra"
noncomputable def pg41M : Mundo := presenta baseL 41 pg41extra

private noncomputable def pg41G : Grupo := tomaGrupo% "datos/P5-41.serie"
private theorem pg41Gf0 : pg41G.t.bien pg41M.n pg41M.w := by decide +kernel
private theorem pg41Gf1 : buscar pg41M pg41G.b pg41G.mascara pg41G.t.a pg41G.d.a pg41G.a := by decide +kernel
private theorem pg41Gf2 : buscar pg41M pg41G.b pg41G.mascara pg41G.t.b pg41G.d.b pg41G.l := by decide +kernel
private theorem pg41Gf3 : buscar pg41M pg41G.b pg41G.mascara pg41G.t.c pg41G.d.c pg41G.c := by decide +kernel
private theorem pg41Gf4 : enlaza pg41M pg41G.t pg41G.d 1 pg41G.u := by decide +kernel
private theorem pg41Gf5 : enlaza pg41M pg41G.t pg41G.d 2 pg41G.v := by decide +kernel
private theorem pg41Gf6 : enlaza pg41M pg41G.t pg41G.d 3 pg41G.w := by decide +kernel
private theorem reglaspg41G : Reglas pg41M pg41G :=
  ⟨pg41Gf0,pg41Gf1,pg41Gf2,pg41Gf3,pg41Gf4,pg41Gf5,pg41Gf6⟩

private noncomputable def pg41F : Placa := tomaPlaca% "datos/P5-41.placa"
private theorem pg41Ff0 : pg41F.normal := by decide +kernel
private theorem pg41Ff1 : sinLetras pg41F.n pg41F.nodos := by decide +kernel
private theorem pg41Ff2 : pg41F.giros := by decide +kernel
private theorem pg41Ff3 : seguidas pg41F.m pg41F.nodos pg41F.cola pg41F.reforzar := by decide +kernel
private theorem pg41Ff4 : presenteEn pg41F.n pg41F.nodos pg41F.pago pg41F.acierto := by decide +kernel
private theorem pg41Ff5 : presenteEn pg41F.n pg41F.nodos pg41F.falta pg41F.fallo := by decide +kernel
private theorem pg41Ff6 : buscar pg41M pg41G.b pg41G.mascara pg41F.idiomas pg41F.destinos pg41F.busqueda := by decide +kernel
private theorem pg41Ff7 : saltos pg41M pg41F.n pg41F.nodos pg41F.falta pg41F.idiomas pg41F.destinos := by decide +kernel
private theorem pg41Ff8 : bordes pg41M.n pg41F.n pg41G.t pg41F.nodos pg41F.pago pg41F.cola := by decide +kernel
private theorem pg41Ff9 : pg41F.publica := by decide +kernel
private theorem listapg41F : Lista pg41M pg41G pg41F :=
  ⟨pg41Ff0,pg41Ff1,pg41Ff2,pg41Ff3,pg41Ff4,pg41Ff5,pg41Ff6,pg41Ff7,pg41Ff8,pg41Ff9⟩

private noncomputable def pg41T : TablaProducto := tomaProducto% "datos/P5-41.prod"
private theorem pg41Tf0 : pg41M.w=28 := by decide +kernel
private theorem pg41Tf1 : acaba pg41M.n pg41T.t := by decide +kernel
private theorem pg41Tf2 : registro pg41M.m pg41T.inicio.cant pg41T.t pg41T.inicio.datos := by decide +kernel
private theorem pg41Tf3 : indica pg41M.m pg41T.lista pg41T.inicio.control := by decide +kernel
private theorem pg41Tf4 : carga pg41M.m pg41T.lista pg41T.t pg41T.v pg41T.completar := by decide +kernel
private theorem pg41Tf5 : buscar pg41M pg41T.b pg41T.mascara pg41T.t.a pg41T.d.x pg41T.da := by decide +kernel
private theorem pg41Tf6 : buscar pg41M pg41T.b pg41T.mascara pg41T.t.b pg41T.d.y pg41T.db := by decide +kernel
private theorem pg41Tf7 : enLetra pg41M pg41T.t pg41T.d 1 pg41T.uno := by decide +kernel
private theorem pg41Tf8 : enLetra pg41M pg41T.t pg41T.d 2 pg41T.dos := by decide +kernel
private theorem pg41Tf9 : enLetra pg41M pg41T.t pg41T.d 3 pg41T.tres := by decide +kernel
private theorem pg41Tf10 : porTres pg41M pg41T.t pg41T.v pg41T.d pg41T.separador := by decide +kernel
private theorem prodpg41T : Probada pg41M pg41T :=
  ⟨pg41Tf0,pg41Tf1,pg41Tf2,pg41Tf3,pg41Tf4,pg41Tf5,pg41Tf6,pg41Tf7,pg41Tf8,pg41Tf9,pg41Tf10⟩

private noncomputable def pg41Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-41-0.ped"
private theorem okpg41Y0 : pg41Y0.todas
    (Testigo.ver columnas pg41F.carta pg41T.inicio sinGiros) := by decide +kernel

private noncomputable def pg41Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-41-1.ped"
private theorem okpg41Y1 : pg41Y1.todas
    (Testigo.ver columnas pg41F.carta pg41T.inicio sinGiros) := by decide +kernel

private noncomputable def pg41Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-41-2.ped"
private theorem okpg41Y2 : pg41Y2.todas
    (Testigo.ver columnas pg41F.carta pg41T.inicio sinGiros) := by decide +kernel

private noncomputable def pg41Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-41-3.ped"
private theorem okpg41Y3 : pg41Y3.todas
    (Testigo.ver columnas pg41F.carta pg41T.inicio sinGiros) := by decide +kernel

private noncomputable def pg41Y4 : Coleccion Testigo := tomaTestigos% "datos/P5-41-4.ped"
private theorem okpg41Y4 : pg41Y4.todas
    (Testigo.ver columnas pg41F.carta pg41T.inicio sinGiros) := by decide +kernel

noncomputable def pg41Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg41Y0) (bancoP pg41Y1)) (Coleccion.rama (bancoP pg41Y2) (Coleccion.rama (bancoP pg41Y3) (bancoP pg41Y4))))

theorem pg41Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg41M A 41) :
    Acredita (Excepcion A columnas) pg41Banco := by
  have a := listapg41F.menu reglaspg41G (M:=A) h
  have u := prodpg41T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg41Y0) (aceptaP z a u (no_gira _) okpg41Y1)) (acreditar (aceptaP z a u (no_gira _) okpg41Y2) (acreditar (aceptaP z a u (no_gira _) okpg41Y3) (aceptaP z a u (no_gira _) okpg41Y4))))

#print axioms pg41Verificado

end Particion592.Nucleo.Caso5

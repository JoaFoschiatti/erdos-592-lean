import LocCaso8
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso8
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg26extra : Nat := tomaNumero% "datos/P8-26.extra"
noncomputable def pg26M : Mundo := presenta baseL 26 pg26extra

private noncomputable def pg26G : Grupo := tomaGrupo% "datos/P8-26.serie"
private theorem pg26Gf0 : pg26G.t.bien pg26M.n pg26M.w := by decide +kernel
private theorem pg26Gf1 : buscar pg26M pg26G.b pg26G.mascara pg26G.t.a pg26G.d.a pg26G.a := by decide +kernel
private theorem pg26Gf2 : buscar pg26M pg26G.b pg26G.mascara pg26G.t.b pg26G.d.b pg26G.l := by decide +kernel
private theorem pg26Gf3 : buscar pg26M pg26G.b pg26G.mascara pg26G.t.c pg26G.d.c pg26G.c := by decide +kernel
private theorem pg26Gf4 : enlaza pg26M pg26G.t pg26G.d 1 pg26G.u := by decide +kernel
private theorem pg26Gf5 : enlaza pg26M pg26G.t pg26G.d 2 pg26G.v := by decide +kernel
private theorem pg26Gf6 : enlaza pg26M pg26G.t pg26G.d 3 pg26G.w := by decide +kernel
private theorem reglaspg26G : Reglas pg26M pg26G :=
  ⟨pg26Gf0,pg26Gf1,pg26Gf2,pg26Gf3,pg26Gf4,pg26Gf5,pg26Gf6⟩

private noncomputable def pg26F : Placa := tomaPlaca% "datos/P8-26.placa"
private theorem pg26Ff0 : pg26F.normal := by decide +kernel
private theorem pg26Ff1 : sinLetras pg26F.n pg26F.nodos := by decide +kernel
private theorem pg26Ff2 : pg26F.giros := by decide +kernel
private theorem pg26Ff3 : seguidas pg26F.m pg26F.nodos pg26F.cola pg26F.reforzar := by decide +kernel
private theorem pg26Ff4 : presenteEn pg26F.n pg26F.nodos pg26F.pago pg26F.acierto := by decide +kernel
private theorem pg26Ff5 : presenteEn pg26F.n pg26F.nodos pg26F.falta pg26F.fallo := by decide +kernel
private theorem pg26Ff6 : buscar pg26M pg26G.b pg26G.mascara pg26F.idiomas pg26F.destinos pg26F.busqueda := by decide +kernel
private theorem pg26Ff7 : saltos pg26M pg26F.n pg26F.nodos pg26F.falta pg26F.idiomas pg26F.destinos := by decide +kernel
private theorem pg26Ff8 : bordes pg26M.n pg26F.n pg26G.t pg26F.nodos pg26F.pago pg26F.cola := by decide +kernel
private theorem pg26Ff9 : pg26F.publica := by decide +kernel
private theorem listapg26F : Lista pg26M pg26G pg26F :=
  ⟨pg26Ff0,pg26Ff1,pg26Ff2,pg26Ff3,pg26Ff4,pg26Ff5,pg26Ff6,pg26Ff7,pg26Ff8,pg26Ff9⟩

private noncomputable def pg26T : TablaProducto := tomaProducto% "datos/P8-26.prod"
private theorem pg26Tf0 : pg26M.w=28 := by decide +kernel
private theorem pg26Tf1 : acaba pg26M.n pg26T.t := by decide +kernel
private theorem pg26Tf2 : registro pg26M.m pg26T.inicio.cant pg26T.t pg26T.inicio.datos := by decide +kernel
private theorem pg26Tf3 : indica pg26M.m pg26T.lista pg26T.inicio.control := by decide +kernel
private theorem pg26Tf4 : carga pg26M.m pg26T.lista pg26T.t pg26T.v pg26T.completar := by decide +kernel
private theorem pg26Tf5 : buscar pg26M pg26T.b pg26T.mascara pg26T.t.a pg26T.d.x pg26T.da := by decide +kernel
private theorem pg26Tf6 : buscar pg26M pg26T.b pg26T.mascara pg26T.t.b pg26T.d.y pg26T.db := by decide +kernel
private theorem pg26Tf7 : enLetra pg26M pg26T.t pg26T.d 1 pg26T.uno := by decide +kernel
private theorem pg26Tf8 : enLetra pg26M pg26T.t pg26T.d 2 pg26T.dos := by decide +kernel
private theorem pg26Tf9 : enLetra pg26M pg26T.t pg26T.d 3 pg26T.tres := by decide +kernel
private theorem pg26Tf10 : porTres pg26M pg26T.t pg26T.v pg26T.d pg26T.separador := by decide +kernel
private theorem prodpg26T : Probada pg26M pg26T :=
  ⟨pg26Tf0,pg26Tf1,pg26Tf2,pg26Tf3,pg26Tf4,pg26Tf5,pg26Tf6,pg26Tf7,pg26Tf8,pg26Tf9,pg26Tf10⟩

private noncomputable def pg26Y0 : Coleccion Testigo := tomaTestigos% "datos/P8-26-0.ped"
private theorem okpg26Y0 : pg26Y0.todas
    (Testigo.ver columnas pg26F.carta pg26T.inicio sinGiros) := by decide +kernel

private noncomputable def pg26Y1 : Coleccion Testigo := tomaTestigos% "datos/P8-26-1.ped"
private theorem okpg26Y1 : pg26Y1.todas
    (Testigo.ver columnas pg26F.carta pg26T.inicio sinGiros) := by decide +kernel

private noncomputable def pg26Y2 : Coleccion Testigo := tomaTestigos% "datos/P8-26-2.ped"
private theorem okpg26Y2 : pg26Y2.todas
    (Testigo.ver columnas pg26F.carta pg26T.inicio sinGiros) := by decide +kernel

private noncomputable def pg26Y3 : Coleccion Testigo := tomaTestigos% "datos/P8-26-3.ped"
private theorem okpg26Y3 : pg26Y3.todas
    (Testigo.ver columnas pg26F.carta pg26T.inicio sinGiros) := by decide +kernel

private noncomputable def pg26Y4 : Coleccion Testigo := tomaTestigos% "datos/P8-26-4.ped"
private theorem okpg26Y4 : pg26Y4.todas
    (Testigo.ver columnas pg26F.carta pg26T.inicio sinGiros) := by decide +kernel

private noncomputable def pg26Y5 : Coleccion Testigo := tomaTestigos% "datos/P8-26-5.ped"
private theorem okpg26Y5 : pg26Y5.todas
    (Testigo.ver columnas pg26F.carta pg26T.inicio sinGiros) := by decide +kernel

noncomputable def pg26Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg26Y0) (Coleccion.rama (bancoP pg26Y1) (bancoP pg26Y2))) (Coleccion.rama (bancoP pg26Y3) (Coleccion.rama (bancoP pg26Y4) (bancoP pg26Y5))))

theorem pg26Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg26M A 26) :
    Acredita (Excepcion A columnas) pg26Banco := by
  have a := listapg26F.menu reglaspg26G (M:=A) h
  have u := prodpg26T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg26Y0) (acreditar (aceptaP z a u (no_gira _) okpg26Y1) (aceptaP z a u (no_gira _) okpg26Y2))) (acreditar (aceptaP z a u (no_gira _) okpg26Y3) (acreditar (aceptaP z a u (no_gira _) okpg26Y4) (aceptaP z a u (no_gira _) okpg26Y5))))

#print axioms pg26Verificado

end Particion592.Nucleo.Caso8

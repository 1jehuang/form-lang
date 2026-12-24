#!/usr/bin/env bash
# Workstation qualification, after scripts/kernel/build.sh form-kernel.
# Run against the published launcher and ELF. Do not fall back to another backend.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
export FORM="$PWD/../../form"
test -x ../../.lake/serverless/form-kernel
test -r ../../.lake/serverless/form-kernel.elf

# Exercise both boot policies and the paired service on this exact launcher.
python3 -B -Werror -m unittest -v test_newc test_boot_abi test_pair_policy test_pipe_edge
python3 -B -Werror test_pid_edge.py --proof
python3 -B -Werror test_pid_edge.py --kernel "$PWD/../../.lake/serverless/form-kernel"

python3 -B -Werror -m unittest -v \
    test_arena test_bench_workloads test_capacity test_deferred test_device \
    test_egress test_egress_budget test_file_times test_fork_safety \
    test_host_egress test_host_vault test_launch_policy test_name_pages test_namespace_boundary \
    test_parallel test_peer test_peer_float test_peer_receipt test_peer_return \
    test_peer_worker test_policy_page test_portal test_restore_law test_select test_task_bounds \
    test_trap_barrier test_twin test_uplink test_vault test_volume
# Native Linux ABI cases, paired Form rejections, and guest comparisons.
python3 -B -Werror -m unittest -v \
    test_abipolicy test_aioretire test_anonflags test_anonopen test_archiveapp test_attributeat test_batchmessages \
    test_binding test_bootdevices test_cachequery test_cachescope test_charfiles test_clockcontrol \
    test_clockevent test_clockorigin test_clockowner test_clonesequence test_clonethree \
    test_creds test_curlapp test_datagrams test_datagramvec test_desktopipc test_devicenodes \
    test_dirhandles test_displayapp test_editorapp test_eventwait test_exchange test_execat \
    test_exechandles test_execseals test_execsequence test_extendedtty test_fifo test_fifofd \
    test_fifointerrupt test_fifonames test_fifoopen test_fifopayload test_fifopoll \
    test_fifoschedule test_fileadvice test_filehandles test_filevectors test_filewatch \
    test_flagcontrol test_forkalias test_futexv test_guard test_guardattach test_guardeval \
    test_guardinherit test_guardprctl test_guardverify test_guitoolkit test_handleorder \
    test_ifquery test_inodeflags test_interfaceapp test_legacymeta test_libfilter \
    test_libinterface test_libring test_linkhandles test_maskevents test_mdbus \
    test_memadvice test_memfd test_mempolicy test_messagesignal test_mount test_mountapps \
    test_mountids test_mountproc test_moveseals test_namedmessages test_namedqueues \
    test_namelookup test_nativeaio test_newlink test_niriconfig test_nldata test_nldispatch \
    test_nlhandles test_nloptions test_nlreply test_nlsocket test_noatime test_noticeflagsfd \
    test_notifyapp test_openhow test_openpolicy test_packageapp test_pagealias \
    test_pagelocation test_pairdelivery test_pairoptions test_pairstamp test_pathhandle \
    test_pathmount test_pathunixdata test_peer_sites test_pollmasks test_post test_postaddress \
    test_postautobind test_postdata test_posthandles test_postmsg test_postqueue \
    test_postroute test_procapps test_procboot test_procdevice test_procemit \
    test_processdescriptor test_procfile test_procfrontend test_procguard test_prochandle \
    test_prochandles test_procidentity test_procidle test_procmagic test_procmaps \
    test_procopen test_procpoll test_procreadlink test_procregister test_procreport \
    test_procsystem test_procwindow test_queuenotice test_rangehints test_ringdescriptors \
    test_ringdispatch test_ringengine test_ringflush test_ringio test_ringmap test_ringpoll \
    test_ringstate test_rsequser test_schedulerabi test_scopednames test_sealcontrol \
    test_sealed test_sealwrites test_segmentipc test_selfvectors test_semset \
    test_servicekeys test_sessionbusapp test_shared test_sharedalias test_sharedqueueapp \
    test_sharedreference test_shellsessionapp test_signaldescriptor test_signalsequence \
    test_signalwait test_socketcred test_socketmove test_socketwire test_solocontext test_spawnattr test_spawnhandle \
    test_specialpaths test_splicepipe test_statcounts test_statdevice test_stathandles test_streamrights \
    test_swapapps test_swapdirs test_symlinkalias test_sysmessage test_systemfilesapp test_systemunitsapp test_taskbarrier \
    test_temppublish test_terminalapp test_tmuxapp test_treeopen test_tty_utf8 test_ttycontrol test_ttyforeground test_ttyhandles \
    test_ttyjob test_ttynodes test_ttypoll test_ttyread test_ttyroute test_ttysettings \
    test_ttystat test_ttystate test_ttywrite test_udpbridge test_udphandles test_udpsockets \
    test_unixmessages test_unixnames test_unixpaths test_unixrights test_unnamed test_userattrs \
    test_vectoradvice test_vectorstaging test_vmaguards test_waitdescriptor test_watchfile \
    test_rootidentity test_rootpeers test_rootsignals test_rootstat test_waitrestart \
    test_pairlease test_pairloan test_loancycle test_pairtransfer test_pairrelay test_rightswait test_rightspressure \
    test_corelimit test_namedpass test_senderprobe test_streamtag test_console_node \
    test_killtid test_detachcwd test_widethreads test_apizone test_apiseed test_apiproc \
    test_apistat test_apistats test_apitable test_apihard test_apitmp test_apiopen \
    test_apiprobe test_apipaths test_procfdopen \
    test_cgentries test_cgindex test_cgmake test_cgpid test_cgtask test_cgview \
    test_cgprobe test_cglifecycle test_cgtarget test_cgclone test_cloneplace \
    test_clockchange test_procfdeexec test_pdinfo test_pidinfo \
    test_watchnames test_wayland test_waylandpath test_workstationapps test_zeromap
# Boot images, PTY conformance, application and installed-agent scenarios.
python3 -B -Werror -m unittest -v \
    test_image_laws test_image_source test_newc_name test_newc_extent \
    test_initramfs test_distro_boot test_audio_image test_session_bus_image \
    test_archpkg test_ownerabi test_ltp_checks \
    test_large_maps test_foot_surface test_editor_pty \
    test_browser_jobs test_alpm_transaction test_oci_bundle \
    test_niri_image test_jstack_workspace test_jstack_status test_jstack_image \
    test_socket_activation test_tmux_session test_openbox_image test_epoll_tree \
    test_stream_prefix test_nvim_image test_niri_session
python3 -B -Werror test_differential.py
python3 -B -Werror test_app_matrix.py
python3 -B -Werror -m unittest -v \
    test_machine.FormArchitecture test_machine.FormKernel test_machine.FormDirect test_machine.FormApplications
